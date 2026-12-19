package main
import ("encoding/json";"fmt";"os")
func main(){ b,_:=os.ReadFile(os.Args[1]); var v interface{}; fmt.Println("## go encoding/json"); if err:=json.Unmarshal(b,&v);err!=nil{fmt.Println("ERROR:",err)} else {fmt.Println("parsed ok")} }
