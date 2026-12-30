//! Polyhedra Gallery — showcases `fabio-polyhedra` (BOSL2's Platonic, Archimedean,
//! Catalan, trapezohedron, antiprism, geodesic sphere, and stellated solids).

use fabio::polyhedra::{
    FaceDown, PolyhedronKind, antiprism, geodesic_sphere, polyhedron, trapezohedron,
};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};
use std::path::PathBuf;

fn main() {
    let out = BuildOutput::eval(vec![], || {
        let r = 14.mm().circumradius();
        let items: Vec<(&str, Solid)> = vec![
            (
                "icosahedron",
                polyhedron(PolyhedronKind::Icosahedron, r, FaceDown::Largest).solid(),
            ),
            (
                "dodecahedron",
                polyhedron(PolyhedronKind::Dodecahedron, r, FaceDown::Largest).solid(),
            ),
            (
                "truncated_icosahedron",
                polyhedron(PolyhedronKind::TruncatedIcosahedron, r, FaceDown::Sides(6)).solid(),
            ),
            (
                "rhombicosidodecahedron",
                polyhedron(
                    PolyhedronKind::Rhombicosidodecahedron,
                    r,
                    FaceDown::Sides(5),
                )
                .solid(),
            ),
            (
                "snub_cube",
                polyhedron(PolyhedronKind::SnubCube, r, FaceDown::Sides(4)).solid(),
            ),
            (
                "snub_dodecahedron",
                polyhedron(PolyhedronKind::SnubDodecahedron, r, FaceDown::Sides(5)).solid(),
            ),
            (
                "rhombic_dodecahedron",
                polyhedron(PolyhedronKind::RhombicDodecahedron, r, FaceDown::Largest).solid(),
            ),
            (
                "rhombic_triacontahedron",
                polyhedron(PolyhedronKind::RhombicTriacontahedron, r, FaceDown::Largest).solid(),
            ),
            (
                "pentagonal_icositetrahedron",
                polyhedron(
                    PolyhedronKind::PentagonalIcositetrahedron,
                    r,
                    FaceDown::Largest,
                )
                .solid(),
            ),
            (
                "d10_trapezohedron",
                trapezohedron(5, 13.mm().rad(), 15.mm())
                    .orient_face_down(FaceDown::Largest)
                    .solid(),
            ),
            (
                "hex_antiprism",
                antiprism(6, 11.mm().edge_length())
                    .orient_face_down(FaceDown::Largest)
                    .solid(),
            ),
            (
                "geodesic_f2",
                geodesic_sphere(2, 14.mm().rad())
                    .orient_face_down(FaceDown::Largest)
                    .solid(),
            ),
        ];

        let mut plate = Plate::new();
        for (idx, (name, solid)) in items.into_iter().enumerate() {
            let col = (idx % 4) as f64;
            let row = (idx / 4) as f64;
            let x = (col - 1.5) * 36.0;
            let y = (1.0 - row) * 36.0;
            let placed = solid.align(Align::Bottom, Bed::z0()).named(name);
            plate = plate.place(
                placed,
                Placement::Exact(RigidTransform::translation(x.mm(), y.mm(), 0.mm())),
            );
        }
        BuildOutput::from_plate(plate)
    });

    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let png = docs_dir.join("polyhedra_gallery.png");
    render_single(&out, None, ViewKind::Iso, None, 1200, &png)
        .expect("polyhedra gallery render should succeed");
    println!("rendered {}", png.display());
}
