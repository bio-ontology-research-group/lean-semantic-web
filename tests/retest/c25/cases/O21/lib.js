function getEnglishLabel(resource) {
	var labelProperty = TermFactory.namedNode("http://www.w3.org/2000/01/rdf-schema#label");
	var labels = $data.find(resource, labelProperty, null);
	for(;;) {
		var labelTriple = labels.next();
		if(!labelTriple) {
			return null;
		}
		var label = labelTriple.object;
		if(label.isLiteral() && label.language.startsWith("en")) {
			labels.close();
			return label.value;
		}
	}
}
function getEnglishLabelLex(resource) {
	var labelProperty = TermFactory.namedNode("http://www.w3.org/2000/01/rdf-schema#label");
	var labels = $data.find(resource, labelProperty, null);
	for(;;) {
		var labelTriple = labels.next();
		if(!labelTriple) { return null; }
		var label = labelTriple.object;
		if(label.isLiteral() && label.language.startsWith("en")) {
			labels.close();
			return label.lex;
		}
	}
}
function viaValue($this)  { var l = getEnglishLabel($this);    return { message: "label.value gave: " + l + " (typeof " + (typeof l) + ")" }; }
function viaLex($this)    { var l = getEnglishLabelLex($this); return { message: "label.lex gave: " + l + " (typeof " + (typeof l) + ")" }; }
