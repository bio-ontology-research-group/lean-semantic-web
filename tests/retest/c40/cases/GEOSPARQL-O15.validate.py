import json, geojson, shapely.geometry as sg
for label,txt in [("the object Requirement 27 gives",'{"geometry": null}'),("a GeoJSON Feature with null geometry",'{"type":"Feature","geometry":null,"properties":{}}'),("empty GeometryCollection",'{"type":"GeometryCollection","geometries":[]}'),("a point",'{"type":"Point","coordinates":[1,1]}')]:
    o=geojson.loads(txt)
    if not hasattr(o,'is_valid'):
        print(label,":",txt,"\n   geojson library: parsed as a plain JSON dict, not a GeoJSON object (no 'type' member)")
        try: sg.shape(o)
        except Exception as e: print("   shapely.shape ->",type(e).__name__+":",e)
        continue
    try: s=sg.shape(o); sh="shapely.shape -> "+s.wkt
    except Exception as e: sh="shapely.shape -> "+type(e).__name__+": "+str(e)
    print(label,":",txt,"\n   geojson.is_valid:",o.is_valid, "| errors:",o.errors() or None,"\n  ",sh)
