package main
import ("fmt";"io";"net/http")
func main(){ r,err:=http.Get("http://127.0.0.1:18088/x"); if err!=nil{fmt.Println(err);return}; b,err:=io.ReadAll(r.Body); fmt.Printf("go status %d bytes %d err=%v %q\n", r.StatusCode,len(b),err,b)}
