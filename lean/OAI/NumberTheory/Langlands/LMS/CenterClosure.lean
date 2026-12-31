module

public import OAI.NumberTheory.Langlands.LMS.CenterAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic

public section

namespace OAI.NumberTheory.Langlands.LMS

theorem centerAPI : CenterAPI where
  cen S := {
    dist_act := S.dist_act
    dist_mul_sq hx hx' _ _ := hx.dist_mul_sq_left hx' _ _
    zero := S.centered_zero _
    act {_ _} e {_} hx := hx.act e
    mul hx hy := hx.mul hy
    closed := S.isClosed_centered
    convex := S.geoConvex_centered
    dilate t hx := hx.dilate t
  }

end OAI.NumberTheory.Langlands.LMS
