package main
import ("encoding/json";"fmt";"os")
func main(){ b,_:=os.ReadFile(os.Args[1]); var m map[string]interface{}; err:=json.Unmarshal(b,&m); fmt.Println("go encoding/json: err =",err,"id =",m["id"]) }
