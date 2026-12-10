package main
import ("fmt";"os";"sort";"crypto/sha256";"path/filepath";"strings"
 "github.com/piprate/json-gold/ld")
func main(){
 for _,name:=range []string{"issue233","champin","hafeok_iri","control"}{
  files,_:=filepath.Glob("../data/"+name+"/*.nq"); sort.Strings(files)
  c:=map[string]int{}; errs:=0
  for _,f:=range files{
   b,_:=os.ReadFile(f)
   proc:=ld.NewJsonLdProcessor(); opts:=ld.NewJsonLdOptions("")
   opts.Format="application/n-quads"; opts.Algorithm="URDNA2015"; opts.InputFormat="application/n-quads"
   res,err:=proc.Normalize(string(b),opts)
   var h string
   if err!=nil{errs++;h="ERR "+err.Error()}else{ s:=res.(string); ls:=strings.Split(strings.TrimSpace(s),"\n"); sort.Strings(ls); h=fmt.Sprintf("%x",sha256.Sum256([]byte(strings.Join(ls,"\n")+"\n")))[:12]}
   c[h]++}
  fmt.Println("json-gold URDNA2015",name,"errors",errs,len(c),"distinct",c)}
}
