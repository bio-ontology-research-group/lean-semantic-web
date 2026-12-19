package main
import ("fmt";"net/url")
func main(){ u,_:=url.Parse("https://controller.example/123#key-456"); doc:="https://controller.example/123"
 fmt.Printf("go url.Fragment: %q -> doc id + fragment = %s\n",u.Fragment,doc+u.Fragment)}
