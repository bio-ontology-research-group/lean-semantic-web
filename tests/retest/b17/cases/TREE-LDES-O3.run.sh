L=$DATA/semweb-audit-scratch/newdefects/new-web/ldes
for opts in "" "--after 2025-01-01T00:00:00Z" "--before 2024-01-01T00:00:00Z"; do
  echo "## ldes-client options: [$opts]"
  : > tmp/o3-server.log
  timeout 200 $L/node_modules/node/bin/node $L/node_modules/ldes-client/dist/bin/cli.js $opts --url-is-view http://127.0.0.1:18921/root 2>&1 | grep -v "^\s*$" | cut -c1-200
  echo "-- requests seen by the server:"; cat tmp/o3-server.log
done
