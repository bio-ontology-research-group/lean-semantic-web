package main
import ("encoding/json";"fmt";"os";"strings")
func main(){ b,_:=os.ReadFile(os.Args[1]); dec:=json.NewDecoder(strings.NewReader(string(b))); dec.UseNumber(); var m map[string]interface{}; dec.Decode(&m)
 for _,k:=range []string{"i","f","e","e2","frac","big"}{ n:=m[k].(json.Number); _,ierr:=n.Int64(); fmt.Printf("go json.Number %s = %s ; Int64() ok: %v\n",k,n.String(),ierr==nil)} }
