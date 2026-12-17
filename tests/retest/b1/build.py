import json, os
W='$DATA/semweb-audit-scratch/retest/b1'
OUT='$DATA/lean-semantic-web-site/defectdata/tests/b1.json'
man=json.load(open('$DATA/lean-semantic-web-site/defectdata/tests/b1.manifest.json'))
ids=[e['id'] for e in man['entries']]
def lines(id,tool):
    return [l.rstrip('\n') for l in open('%s/outputs/%s.%s.txt'%(W,id,tool),errors='replace')]
def pick(id,tool,pats=None,n=8,skip=()):
    ls=[l for l in lines(id,tool) if l.strip() and not l.startswith('#') and not l.startswith('Warning') and not l.startswith('  SXWN') and not l.startswith('  ') and not l.startswith('## ')]
    if pats: ls=[l for l in ls if any(p in l for p in pats)]
    assert ls,(id,tool,pats)
    return '\n'.join(ls[:n])
def inp(id,label,file,maxl=40):
    t=open(W+'/'+file).read().rstrip('\n').split('\n')[:maxl]
    return {'label':label,'text':'\n'.join(t),'file':file}
def im(tool,ver,beh,out,cl): return {'tool':tool,'version':ver,'behaviour':beh,'output':out,'cluster':cl}
R={}
def put(id,effect,inpt,impls,follows,diff,summ,reason=None):
    R[id]={'effect':effect,'reason':reason,'input':inpt,'impls':impls,'follows_text':follows,'difference':diff,'summary':summ}
    json.dump(R,open(OUT+'.partial','w'),indent=1,ensure_ascii=False)
V=dict(rdflib='7.2.1',oxi='0.5.14',rdf4j='5.1.4',jena='6.3.0',rapper='2.0.16 (Raptor)',saxon='SaxonC-HE 13.1 (saxonche 13.1.1)',ep='5.1.4',xs='4.3.2',lxml='6.2.1 (libxml2 2.14.6)',xe11='Xerces-J 2.11.0 XSD 1.1 beta (xercesImpl-xsd11 2.12-beta-r1667115)',xe10='2.12.2',owlrl='7.6.2 (rdflib 7.6.0)')

# ---- NRDFM-6
i='NRDFM-6'; inpt=inp(i,'two container membership triples','cases/NRDFM-6.ttl')
mem=['rdfs#member','rdf-schema#member']
put(i,'constructed',inpt,[
 im('owlrl',V['owlrl'],'RDFS closure derives that the container has rdfs:member x and y, so it treats rdf:_1 and rdf:_2 as sub-properties of rdfs:member without any declaration.',pick(i,'owlrl',['#member']),'A'),
 im('RDF4J SchemaCachingRDFSInferencer',V['rdf4j'],'Derives rdfs:member x and y from rdf:_1 and rdf:_2.',pick(i,'rdf4j',['#member']),'A'),
 im('Jena RDFSRuleReasoner, full level',V['jena'],'Derives rdfs:member x and y from rdf:_1 and rdf:_2.',pick(i,'jena-full',['#member']),'A'),
 im('Jena RDFSRuleReasoner, default level',V['jena'],'Derives nothing: only the two input triples come back, so rdf:_1 and rdf:_2 are not treated as members.',pick(i,'jena-default'),'B'),
 im('Jena command-line infer --rdfs',V['jena'],'Derives nothing from the numbered properties; only the two input triples come back.',pick(i,'jena'),'B'),
],'A','RDFS reasoners with the full RDF/RDFS axioms (owlrl, RDF4J, Jena at full level) derive rdfs:member from rdf:_1 and rdf:_2, while Jena at its default level and its infer command derive nothing.',
 'The numbered container properties rdf:_1, rdf:_2 and so on can only be covered by a rule, since no finite vocabulary file lists them; reasoners that implement that rule do what the text says, and Jena at its default setting leaves them out.')
# ---- NRDFM-7
i='NRDFM-7'; inpt=inp(i,'rdf:subject, rdf:first and rdf:rest used without any declarations','cases/NRDFM-7.ttl')
put(i,'constructed',inpt,[
 im('owlrl',V['owlrl'],'Applies the domain and range sentences: infers ex:st is an rdf:Statement and ex:l and ex:m are rdf:Lists.',pick(i,'owlrl',['#Statement','#List']),'A'),
 im('RDF4J SchemaCachingRDFSInferencer',V['rdf4j'],'Applies the same domain and range sentences and infers Statement and List.',pick(i,'rdf4j',['#Statement','#List']),'A'),
 im('Jena RDFSRuleReasoner, full level',V['jena'],'Applies the same domain and range sentences and infers Statement and List.',pick(i,'jena-full',['#Statement','#List']),'A'),
 im('Jena RDFSRuleReasoner, default level',V['jena'],'Applies none of the sentences; only the input triples come back.',pick(i,'jena-default'),'B'),
 im('Jena command-line infer --rdfs',V['jena'],'Applies none of the sentences; only the input triples come back.',pick(i,'jena'),'B'),
],None,'Reasoners with the full RDF/RDFS axioms treat the domain and range sentences of the list and reification terms as binding; Jena at its default level does not apply them.',
 'The domain and range sentences marked non-normative in the schema document are in fact applied by reasoners that follow the RDF Semantics axioms, but not by Jena at its default setting.')
# ---- NRDFM-11
i='NRDFM-11'; inpt=inp(i,'Example 7 of the RDF/XML document, copied as printed','cases/NRDFM-11.rdf')
def t11(tool): return pick(i,tool,['title'])
put(i,'follows',inpt,[
 im('rdflib',V['rdflib'],'Parses the example and keeps the title exactly as printed, "RDF1.1 XML Syntax" without a space.',t11('rdflib'),'A'),
 im('pyoxigraph',V['oxi'],'Same: title without the space.',t11('pyoxigraph'),'A'),
 im('RDF4J Rio',V['rdf4j'],'Same: title without the space.',t11('rdf4j'),'A'),
 im('Jena riot',V['jena'],'Same: title without the space.',t11('jena'),'A'),
 im('rapper',V['rapper'],'Same: title without the space.',t11('rapper'),'A'),
],'A',None,'All five RDF/XML parsers faithfully return the misprinted title "RDF1.1 XML Syntax" from Example 7, so the typo carries straight into the graph; the outdated example links cannot be tested offline.')
# ---- NRDFM-20
i='NRDFM-20'; inpt=inp(i,'collection of an IRI node, a blank node (nodeID) and a typed node','cases/NRDFM-20.rdf')
def t20(tool): return pick(i,tool,['#first'])
put(i,'uniform',inpt,[
 im('rdflib',V['rdflib'],'Builds a three-cell rdf:first/rdf:rest list whose first values are the nodes themselves (banana, a blank node, pear), ending in rdf:nil.',t20('rdflib'),'A'),
 im('pyoxigraph',V['oxi'],'Same list, first values are the subject nodes.',t20('pyoxigraph'),'A'),
 im('RDF4J Rio',V['rdf4j'],'Same list, first values are the subject nodes.',t20('rdf4j'),'A'),
 im('Jena riot',V['jena'],'Same list, first values are the subject nodes.',t20('jena'),'A'),
 im('rapper',V['rapper'],'Same list, first values are the subject nodes.',t20('rapper'),'A'),
],None,None,'All five parsers add rdf:first with the subject node of each element, which is what the rule means although it literally asks for a string value that element events do not have.')
# ---- 27
i='NRDFM-27'; inpt=inp(i,'decimal lexical forms and the printed digit-weighting formula','cases/NRDFM-27.txt')
lit=pick(i,'literal')
put(i,'uniform',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Reads 123.4567 and 0.125 correctly; 123.4567 times 10000 is exactly 1234567.',pick(i,'saxon',['123.4567','0.125 =>','* 8']),'A'),
 im('elementpath',V['ep'],'Reads the same decimals correctly.',pick(i,'elementpath',['decimal|123.4567','decimal|0.125','* 8']),'A'),
 im('RDF4J',V['rdf4j'],'Accepts and normalises the decimals to their correct values.',pick(i,'rdf4j',['123.4567','0.125']),'A'),
 im('Jena arq',V['jena'],'Accepts the decimals and keeps them as the decimal values 123.4567 and 0.125.',pick(i,'jena',['decimal|123.4567','decimal|0.125']),'A'),
 im('rdflib',V['rdflib'],'Reads the decimals correctly.',pick(i,'rdflib',['123.4567','0.125']),'A'),
 im('literal transcription of the printed formula (script written for this test, not a product)','Python 3.12','Following the printed formula to the letter (minus sign, indices from 0) gives wrong numbers such as 1230 for the digits 1,2,3 and 1250.889 for 123.4567.',lit,'B'),
],'B','Every tested implementation reads decimals correctly, whereas the printed digit-weighting formula, taken literally, gives wrong values.','Real decimal parsers all return the right values, which only works if the printed minus sign and index range in the digit-weighting formulas are read as multiplication and a shifted index; a literal transcription of the text gives wrong numbers.')
# ---- 28
i='NRDFM-28'; inpt=inp(i,'decimal 0.4567 and the document own example sequence','cases/NRDFM-28.txt')
put(i,'uniform',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Decimal 0.4567 round-trips; 0.4567 times 10 is 4.567 as in the document example.',pick(i,'saxon',['decimal|0.4567','* 10)']),'A'),
 im('elementpath',V['ep'],'Same: 4.567 after multiplying by 10.',pick(i,'elementpath',['decimal|0.4567','* 10)']),'A'),
 im('RDF4J',V['rdf4j'],'Keeps 0.4567 and 123.4567 as valid decimals.',pick(i,'rdf4j',['0.4567','123.4567']),'A'),
 im('Jena arq',V['jena'],'Accepts 0.4567 as a decimal.',pick(i,'jena',['decimal|0.4567']),'A'),
 im('rdflib',V['rdflib'],'Reads 0.4567 correctly.',pick(i,'rdflib',['decimal|0.4567']),'A'),
 im('literal transcription of the printed definition (script written for this test, not a product)','Python 3.12','Taking "s0 = f - 10" literally gives the constant -9.5433 forever, not the document own example 4.567, 5.67, 6.7, 7, 0; replacing the minus by a times sign gives the example.',pick(i,'literal'),'B'),
],'B','Implementations behave as if the definition multiplied by 10 (matching the document example), while the printed subtraction yields a constant sequence.','No implementation can follow the subtraction as printed; all of them give the multiplied result that the document own example shows.')
# ---- 29
i='NRDFM-29'; inpt=inp(i,'double and float lexical forms with negative exponents','cases/NRDFM-29.txt')
put(i,'uniform',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Reads 1.5E-3 as 0.0015 and 12e-2 as 0.12.',pick(i,'saxon',['1.5E-3','12e-2']),'A'),
 im('elementpath',V['ep'],'Same values.',pick(i,'elementpath',['double|1.5E-3','double|12e-2']),'A'),
 im('RDF4J',V['rdf4j'],'Accepts negative exponents as valid doubles.',pick(i,'rdf4j',['1.5E-3','12e-2']),'A'),
 im('Jena arq',V['jena'],'Accepts negative exponents (cast succeeds).',pick(i,'jena',['double|1.5E-3','double|12e-2']),'A'),
 im('rdflib',V['rdflib'],'Reads 1.5E-3 as 0.0015.',pick(i,'rdflib',['double|1.5E-3','double|12e-2']),'A'),
 im('literal transcription of scientificMap (script written for this test, not a product)','Python 3.12','The exponent is passed to a function that only accepts a number with a decimal point and no sign, so every exponent, positive or negative, is refused.',pick(i,'literal'),'B'),
],'B','All real implementations read negative exponents; the printed rule, taken literally, cannot read any exponent.','Every tested implementation reads numbers like 1.5E-3 correctly, while the rule as printed would refuse them.')
# ---- 30
i='NRDFM-30'; inpt=inp(i,'decimal, double and float values to put in canonical form','cases/NRDFM-30.txt')
put(i,'constructed',inpt,[
 im('RDF4J normalize',V['rdf4j'],'Produces the scientific canonical form the document describes: 123.4567 becomes 1.234567E2, 100 becomes 1.0E2, 0.0012345 becomes 1.2345E-3; decimals stay plain.',pick(i,'rdf4j',['double|123.4567','double|100','double|0.0012345','decimal|0123']),'A'),
 im('Saxon-HE (XPath)',V['saxon'],'Writes doubles in XPath string form, plain digits inside the common range (123.4567, 100) and E notation only for large values; this is not the XSD scientific canonical form.',pick(i,'saxon',['double|123.4567','double|100','double|1234567.0']),'B'),
 im('elementpath',V['ep'],'Plain digits for all of these doubles (1234567 for 1234567.0).',pick(i,'elementpath',['double|123.4567','double|100','double|1234567.0']),'B'),
 im('Jena arq',V['jena'],'Keeps the lexical form as written; no canonical rewriting.',pick(i,'jena',['double|123.4567','double|100']),'B'),
 im('rdflib',V['rdflib'],'Keeps (or plainly reprints) the value, e.g. 123.4567 and 100.0.',pick(i,'rdflib',['double|123.4567','double|100']),'B'),
 im('literal transcription of the canonical maps (script written for this test, not a product)','Python 3.12','The printed maps use an undefined variable i in place of n, so they cannot run at all.',pick(i,'literal'),'C'),
],None,'Only RDF4J rewrites doubles into the scientific canonical form; the other tools keep or reprint plain digits, and the printed algorithm cannot be executed because of its unbound variable.','Of the tools tried only RDF4J produces the scientific canonical form that these maps define; the printed text itself cannot be run as written because it names an undefined variable.')
# ---- 31
i='NRDFM-31'; inpt=inp(i,'duration lexical forms: numeral then letter, and letter then numeral','cases/NRDFM-31.txt')
put(i,'uniform',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Accepts the usual number-then-letter form (P1Y2M3DT4H5M6.7S, P14M) and rejects letter-then-number (P1M1Y, P1YM).',pick(i,'saxon',['6.7S =>','P14M','P1M1Y']),'A'),
 im('elementpath',V['ep'],'Same: number-then-letter accepted, letter-first rejected.',pick(i,'elementpath',['6.7S =>','P14M','P1M1Y']),'A'),
 im('RDF4J',V['rdf4j'],'Same: valid for number-then-letter, invalid for P1M1Y and P1YM.',pick(i,'rdf4j',['6.7S','P14M','P1M1Y']),'A'),
 im('Jena arq',V['jena'],'Same: the cast works for P14M and fails (empty result) for P1M1Y.',pick(i,'jena',['6.7S','P14M','P1M1Y']),'A'),
 im('rdflib',V['rdflib'],'Same: P14M read as 1 year 2 months, P1M1Y gives no value.',pick(i,'rdflib',['6.7S','P14M','P1M1Y']),'A'),
],None,None,'Every implementation puts the number before the unit letter, the opposite of what the printed fragment rule says, and all refuse the letter-first order.')
# ---- 33
i='NRDFM-33'; inpt=inp(i,'dateTime and time lexical forms with hour, minute, second','cases/NRDFM-33.txt')
put(i,'none',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Reads the hour, minute and second parts correctly; 24:00:00 becomes midnight of the next day.',pick(i,'saxon',['13:20:30.5 =>','24:00:00 =>']),'A'),
 im('elementpath',V['ep'],'Same results.',pick(i,'elementpath',['13:20:30.5 =>','24:00:00 =>']),'A'),
 im('RDF4J',V['rdf4j'],'Accepts the forms; normalises 24:00:00 dateTime to the next day.',pick(i,'rdf4j',['13:20:30.5','24:00:00']),'A'),
 im('Jena arq',V['jena'],'Accepts all forms.',pick(i,'jena',['13:20:30.5','24:00:00']),'A'),
 im('rdflib',V['rdflib'],'Reads 13:20:30.5 correctly (it does not support the 24:00:00 end-of-day form, which is a separate limitation).',pick(i,'rdflib',['dateTime|2000-01-01T13:20:30.5']),'A'),
],None,None,'The wrongly named variables in the date-time mapping have no effect: every tool reads hour, minute and second correctly.')
# ---- 34
i='NRDFM-34'; inpt=inp(i,'gDay lexical forms with and without a time zone','cases/NRDFM-34.txt')
put(i,'none',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Reads ---15, ---15Z and ---05-05:00; rejects day 32.',pick(i,'saxon',['---15 =>','---15Z','---32']),'A'),
 im('elementpath',V['ep'],'Same.',pick(i,'elementpath',['---15 =>','---15Z','---32']),'A'),
 im('RDF4J',V['rdf4j'],'Same acceptance; ---32 is invalid.',pick(i,'rdf4j',['---15|','---15Z','---32']) if False else pick(i,'rdf4j',['gDay|---15 ','gDay|---15Z','gDay|---32']),'A'),
 im('Jena arq',V['jena'],'Same acceptance; ---32 fails the cast.',pick(i,'jena',['gDay|---15 ','gDay|---15Z','gDay|---32']),'A'),
],None,None,'The malformed first Return line in the day mapping has no visible effect: all tools that support gDay (rdflib was left out because it has no gDay support) read days and time zones correctly.')
# ---- 35
i='NRDFM-35'; inpt=inp(i,'gMonth values with and without time zone','cases/NRDFM-35.txt')
put(i,'constructed',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Gives the canonical form from the month of the value: --05+00:00 becomes --05Z.',pick(i,'saxon',['--05+00:00']),'A'),
 im('elementpath',V['ep'],'Same canonical form built from the month: --05Z.',pick(i,'elementpath',['--05+00:00']),'A'),
 im('RDF4J normalize',V['rdf4j'],'Does not canonicalise gMonth: --05+00:00 comes back unchanged (and --05Z is even refused as invalid).',pick(i,'rdf4j',['--05Z','--05+00:00']),'B'),
],None,'Tools that canonicalise gMonth use the month (never the day, as the printed rule says); RDF4J leaves gMonth literals unchanged.','Tools that rewrite gMonth literals to canonical form use the month, so the printed use of the day is simply ignored; RDF4J does not rewrite them at all (rdflib and Jena were left out: no gMonth value support or no rewriting).')
# ---- 36
i='NRDFM-36'; inpt=inp(i,'dateTime values with seconds from 5.5 up to 69.9','cases/NRDFM-36.txt')
put(i,'uniform',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Accepts seconds up to 59.9 and rejects 60, 65 and 69.9 (not 70 as printed); canonical output is the dateTime form with T.',pick(i,'saxon',['T12:00:05.500','12:00:59.9','12:00:60','12:00:65']),'A'),
 im('elementpath',V['ep'],'Same: seconds must be 0..59.',pick(i,'elementpath',['T12:00:05.500','12:00:59.9','12:00:60','12:00:65']),'A'),
 im('RDF4J',V['rdf4j'],'Same: 60 and above are invalid.',pick(i,'rdf4j',['T12:00:05.500','12:00:59.9','12:00:60','12:00:65']),'A'),
 im('Jena arq',V['jena'],'Same: casts for 60, 65 and 69.9 fail.',pick(i,'jena',['T12:00:05.500','12:00:59.9','12:00:60','12:00:65']),'A'),
 im('rdflib',V['rdflib'],'Same: no value for 60 and above.',pick(i,'rdflib',['T12:00:59.9','T12:00:60','T12:00:65']),'A'),
],None,None,'All tools stop at seconds below 60 although the printed rule allows anything below 70, and the canonical dateTime keeps its date-time shape.')
# ---- 39
i='NRDFM-39'; inpt=inp(i,'dates and years of different digit counts and leading zeros','cases/NRDFM-39.txt')
put(i,'constructed',inpt,[
 im('Saxon-HE (XPath)',V['saxon'],'Accepts year 0000, -0001, 0123 and 12345; rejects 012345, 00123 and 123.',pick(i,'saxon',['date|']),'A'),
 im('Jena arq',V['jena'],'Same pattern as Saxon: accepts 0000, -0001, 0123, 12345; rejects 012345, 00123, 123.',pick(i,'jena',['date|']),'A'),
 im('elementpath',V['ep'],'Rejects year 0000 (XSD 1.0 style) but otherwise like Saxon.',pick(i,'elementpath',['date|']),'B'),
 im('RDF4J',V['rdf4j'],'Rejects 0000 and 123 but accepts the leading-zero five-digit years 012345 and 00123.',pick(i,'rdf4j',['date|']),'C'),
 im('rdflib',V['rdflib'],'Only reads plain four-digit years (0123); year 0000, negative and five-digit years give no value.',pick(i,'rdflib',['date|']),'D'),
],None,'The tools disagree on year 0000 and on five-digit years with leading zeros; the grammar rule with its unbalanced parentheses does not settle which is right, though Saxon and Jena match the intended reading.','Implementations disagree on which years the year fragment admits (year zero, leading zeros in five-digit years); the disagreement is real but cannot be blamed on the parenthesis typo alone, since the intended grammar is clear.')
# ---- 41
i='NRDFM-41'; inpt={'label':'restrict dateTimeStamp time-zone facet; restrict whiteSpace of xs:date','text':open(W+'/cases/xsd/41a.xsd').read().strip()+'\n'+open(W+'/cases/xsd/41e.xsd').read().strip(),'file':'cases/xsd/41a.xsd, cases/xsd/41e.xsd'}
put(i,'constructed',inpt,[
 im('xmlschema (XSD 1.1)',V['xs'],'Refuses to loosen explicitTimezone on dateTimeStamp (so a second fixed facet exists, besides whiteSpace) and refuses whiteSpace=replace on xs:date.',pick(i,'xmlschema11',['41a','41e']),'A'),
 im('Xerces-J XSD 1.1 beta',V['xe11'],'Same: both schemas rejected because the facet is fixed in the parent type.',pick(i,'xerces11',['41a','41e']),'A'),
 im('lxml / libxml2 (XSD 1.0 only)',V['lxml'],'Does not know the time-zone facet at all (schema rejected) and accepts whiteSpace=replace on xs:date without complaint.',pick(i,'lxml',['41a','41e']),'B'),
],None,'The two XSD 1.1 validators enforce fixed facets beyond whiteSpace (time zone on dateTimeStamp) and fix whiteSpace on dates; libxml2 knows no time-zone facet and does not enforce the fixed whiteSpace on dates.','In XSD 1.1 validators the explicitTimezone facet is also fixed on dateTimeStamp, so "whiteSpace is the only fixed facet" is not what they implement; xs:QName and xs:NOTATION can also be restricted like any primitive although the list omits them.')
# ---- 42
i='NRDFM-42'; inpt=inp(i,'decimal restricted by totalDigits, instances incl. NaN, INF','cases/xsd/42a.xsd')
inpt['text']=open(W+'/cases/xsd/42a.xsd').read().strip()+'\n'+open(W+'/cases/xsd/42a.inst').read().strip(); inpt['file']='cases/xsd/42a.xsd, cases/xsd/42a.inst'
def s42(t): return pick(i,t,['42a'])
put(i,'none',inpt,[
 im('xmlschema (XSD 1.1)',V['xs'],'totalDigits=3 accepts 123 and 12.3, rejects 1234; NaN, INF and -INF are not decimals at all, so the sentence about them never applies.',s42('xmlschema11'),'A'),
 im('Xerces-J XSD 1.1 beta',V['xe11'],'Same.',s42('xerces11'),'A'),
 im('Xerces-J XSD 1.0',V['xe10'],'Same.',s42('xerces10'),'A'),
 im('lxml / libxml2',V['lxml'],'Same.',s42('lxml'),'A'),
],None,None,'Decimal has no NaN or infinity, so the sentence about them in totalDigits is a harmless leftover: all four validators behave identically and correctly.')
# ---- 43
i='NRDFM-43'; inpt={'label':'explicitTimezone=required on date, time, gYear, gDay','text':open(W+'/cases/xsd/43-date.xsd').read().strip()+'\n'+open(W+'/cases/xsd/43-date.inst').read().strip()+'\n(same for time, gYear, gDay)','file':'cases/xsd/43-*.xsd'}
put(i,'none',inpt,[
 im('xmlschema (XSD 1.1)',V['xs'],'Applies the facet to date, time, gYear and gDay alike: values without zone are invalid, with zone valid.',pick(i,'xmlschema11',['43-date','43-gDay','43-gYear','43-time']),'A'),
 im('Xerces-J XSD 1.1 beta',V['xe11'],'Same on all four types.',pick(i,'xerces11',['43-date','43-gDay','43-gYear','43-time']),'A'),
],None,None,'The facet works on all date and time types and not only on dateTime as the rule is worded; the two XSD 1.1 validators agree (libxml2 has no XSD 1.1 and was left out).')
# ---- 44
i='NRDFM-44'; inpt={'label':'derive maxInclusive 20 from base maxInclusive 10','text':open(W+'/cases/xsd/44a.xsd').read().strip(),'file':'cases/xsd/44a.xsd'}
put(i,'none',inpt,[
 im('xmlschema (XSD 1.1)',V['xs'],'Rejects the schema: a derived maximum above the base maximum is not allowed (reads the rule as "greater than").',pick(i,'xmlschema11',['44a','44c']),'A'),
 im('Xerces-J XSD 1.1 beta',V['xe11'],'Rejects both schemas for the same reason.',pick(i,'xerces11',['44a','44c']),'A'),
 im('lxml / libxml2',V['lxml'],'Rejects both schemas as well.',pick(i,'lxml',['44a','44c']),'A'),
],None,None,'The missing word "than" in the rule changes nothing: all validators refuse a derived upper bound above the base bound.')
# ---- 45
i='NRDFM-45'; inpt={'label':'pattern with the printed ∩ notation, and xs:NCName','text':open(W+'/cases/xsd/45c.xsd').read().strip()+'\n'+open(W+'/cases/xsd/45c.inst').read().strip(),'file':'cases/xsd/45c.xsd, cases/xsd/45a.xsd'}
put(i,'uniform',inpt,[
 im('xmlschema (XSD 1.1)',V['xs'],'xs:NCName behaves as the intersection (abc valid, a:b invalid); the pattern with the printed ∩ is accepted but treats ∩ as an ordinary character, so abc is invalid and only the text "abc ∩ abc" matches.',pick(i,'xmlschema11',['45a','45c']),'A'),
 im('Xerces-J XSD 1.1 beta',V['xe11'],'Same behaviour.',pick(i,'xerces11',['45a','45c']),'A'),
 im('lxml / libxml2',V['lxml'],'Same behaviour.',pick(i,'lxml',['45a','45c']),'A'),
],None,None,'The built-in NCName works as the intended intersection, while the printed ∩ pattern, if used as written, is read as a literal character and matches almost nothing.')
assert set(R)==set(ids),set(ids)-set(R)
json.dump(R,open(OUT,'w'),indent=1,ensure_ascii=False); os.remove(OUT+'.partial')
from collections import Counter; print(Counter(v['effect'] for v in R.values()))
