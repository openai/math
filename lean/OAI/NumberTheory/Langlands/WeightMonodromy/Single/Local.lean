module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.GeoTate
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FRep.LocalBasic

/-!
# Local WD away from coefficient prime: wrappers
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open WeilDegree FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} (hv : v.p.val ≠ p)

include hv

omit [LocalWDData] [LocalWDTheory] in
public theorem localGeo (hx : X.TraceOK) : (X.loc v).LocalGeometric :=
  (localGeometric_iff_of_ne (by rwa [v.resChar_comp])).mpr (hx.1.galRes _)

public theorem wd_iso (hx : X.TraceOK) (hy : Y.TraceOK) (e : X.Iso Y) :
    (X.wd v).Iso (Y.wd v) :=
  (localGeo hv hx).localWD_iso (localGeo hv hy) (e.galRes _)

public theorem wd_prod (hx : X.TraceOK) (hy : Y.TraceOK) :
    ((X.prod Y).wd v).Iso ((X.wd v).prod (Y.wd v)) :=
  (localGeo hv hx).localWD_prod (localGeo hv hy)

public theorem wd_tensor (hx : X.TraceOK) (hy : Y.TraceOK) :
    ((X.tensor Y).wd v).Iso ((X.wd v).tensor (Y.wd v)) :=
  (localGeo hv hx).localWD_tensor (localGeo hv hy)

public theorem wd_dual (hx : X.TraceOK) :
    (X.dual.wd v).Iso (X.wd v).dual := by
  rw [wd, loc, galRes_dual]
  exact (localGeo hv hx).localWD_dual

public theorem wd_tate (hx : X.TraceOK) (a : ℤ) :
    ((X.tate a).wd v).Iso ((X.wd v).tate a) := by
  rw [wd,loc,galRes_tate]
  exact (localGeo hv hx).localWD_tate a

public theorem wd_pi {ι : Type} [Finite ι] {Z : ι → FRep (QpBar p) (AbsGal F)}
    (h : ∀ i, (Z i).TraceOK) :
    ((pi Z).wd v).Iso (WD.pi fun i => (Z i).wd v) :=
  localWD_pi fun i => localGeo hv (h i)

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
