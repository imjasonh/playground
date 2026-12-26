"""One call that repairs and checks an STL."""

from printcheck.mesh import check_mesh
from printcheck.repair import repair_stl
from printcheck.slicing import layer_issues


def check_stl(path: str, expected_parts: int = 1, max_bed: float = 220.0, repair: bool = True) -> list[str]:
    """Repairs the STL in place (unless `repair` is false), then returns every issue code.

    The codes come from `check_mesh` and `layer_issues`. An empty list means the mesh is
    watertight, has the expected parts, sits on the build plate, fits the bed, and slices
    without floating layers.
    """
    if repair:
        repair_stl(path)
    issues = check_mesh(path, expected_parts=expected_parts, max_bed=max_bed)["issues"]
    return issues + layer_issues(path)
