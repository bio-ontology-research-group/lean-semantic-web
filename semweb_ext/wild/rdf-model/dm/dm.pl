use strict; use RDF::Trine; use DBI; use RDF::RDB2RDF;
my $db=shift; my $dbh=DBI->connect("dbi:SQLite:dbname=$db","","",{RaiseError=>1});
my $m=RDF::RDB2RDF->new('DirectMapping', prefix=>'http://ex.org/');
print $m->process_turtle($dbh, namespaces=>{});
