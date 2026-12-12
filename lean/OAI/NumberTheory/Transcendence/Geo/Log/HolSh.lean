module

public import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf
public import OAI.NumberTheory.Transcendence.Geo.Log.Hol
public import OAI.NumberTheory.Transcendence.Geo.Log.DiffSh

/-! # Sheaf of holomorphic (log) forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Analytic HolRing
open Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
  [∀ x : X, Algebra ℂ (A x)] [∀ x : X, HolRing (A x)] [A.IsHol]
  [∀ y : Y, Algebra ℂ (B y)] [∀ y : Y, HolRing (B y)] [B.IsHol]

namespace RingSh

variable {f : Geom (TopSite Y) (TopSite X)} {φ : Map f A B}

variable (A) in
def holC : ℂ →+* A.Sections where
  toFun z := A.sheets.mkGlobal (fun x => algebraMap ℂ (A x) z)
    (Sheets.global_of_regAt (fun x => A.regAt_algebraMap x z))
  map_one' := by ext x; exact map_one (algebraMap ℂ (A x))
  map_zero' := by ext x; exact map_zero (algebraMap ℂ (A x))
  map_add' _ _ := by ext x; exact map_add (algebraMap ℂ (A x)) _ _
  map_mul' _ _ := by ext x; exact map_mul (algebraMap ℂ (A x)) _ _

@[simp] lemma holC_apply (z : ℂ) (x : X) (u) : A.holC z x u = algebraMap ℂ (A x) z := rfl

lemma Map.IsHol.holC (h : φ.IsHol) (z : ℂ) :
    φ.sections (A.holC z) = B.holC z := by
  ext x
  exact (h x).commutes z

end RingSh

namespace DiffSh

@[implicit_reducible]
def hol (P : PrelogSh A) : DiffSh P where
  stalk p := Diff.hol (P.stalk p)
  open_const := (over P A.holC).open_const
  open_logConst := Sheets.open_false _
  chain_repr := by
    rintro (p : X) _ _ x _ ⟨g,hg,rfl,rfl⟩
    choose s hs e using fun i => A.exists_regAt (x i)
    obtain rfl := funext e
    have hc : ContinuousAt (fun q => fun i => value (s i q)) p :=
      continuousAt_pi.mpr (fun i => RingSh.IsHol.continuousAt (hs i))
    obtain ⟨U, hp, h⟩ := TopSite.exists_open_forall
      ((hc.tendsto.eventually hg.eventually_analyticAt).and
        (eventually_all.mpr (fun i => (hs i).eventually)))
    refine ⟨U, ⟨hp⟩, fun q _ => op g (fun i => s i q), fun i q _ => s i q,
      fun i q _ => op (pd i g) (fun j => s j q), ?_, ?_, ?_, rfl, fun _ => rfl, fun _ => rfl,
      fun q z => Diff.hol_chain _ (h q z.down).1⟩
    · exact Sheets.RegOn.good fun q hq => RingSh.IsHol.regAt_op (h q hq).2 (h q hq).1
    · exact fun i => Sheets.RegOn.good fun q hq => (h q hq).2 i
    · exact fun i => Sheets.RegOn.good fun q hq =>
        RingSh.IsHol.regAt_op (h q hq).2 (analyticAt_pd (h q hq).1 i)

lemma hol_stalk (P : PrelogSh A) (p : X) :
    (hol P).stalk p = Diff.hol (P.stalk p) := rfl

lemma hol_over (P : PrelogSh A) : (hol P).Over A.holC :=
  fun z _ => Diff.hol_dx_const _ z

lemma allows_hol {f : Geom (TopSite Y) (TopSite X)}
    {P : PrelogSh A} {Q : PrelogSh B} {a : RingSh.Map f A B}
    (ha : a.IsHol) (φ : P.Map Q a) : (hol P).Allows (hol Q) φ :=
  fun p => Diff.allows_hol (ofIsHom _ (ha p)) (φ.stalk p)

end DiffSh

end OAI.NumberTheory.Transcendence
