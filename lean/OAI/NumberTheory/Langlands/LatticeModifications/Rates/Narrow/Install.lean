module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Core
import OAI.NumberTheory.Langlands.EN.HeatOps
public import OAI.NumberTheory.Langlands.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkRipe

/-!
# Installing a two-stage recoding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real _root_.Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

section
variable {H : Geo finiteKit} {A B C D V : Lab finiteKit} {w d c ε : ℝ}

lemma Heard.right {p : Piece A B} {x y : State H A} (h : Heard w d p x y c ε)
    (z : State H V) : Heard w d (p.comp (.fst ..)) (x ⊗ₑ z) (y ⊗ₑ z) c ε := by
  rwa [Heard, entropy_comp_fst, heat_comp_fst, dist_tens_tens_right]

lemma Heard.rotate {p : Piece A B} {x y : State H A} (h : Heard w d p x y c ε)
    (g : Lab.Gate A C) (s : Piece C D) (eq : ∀ a b, p a = p b ↔ s (g a) = s (g b)) :
    Heard w d s (push g x) (push g y) c ε := by
  rwa [Heard, entropy_push_of g p s eq, heat_push, dist_push, ← heat_eq p (s.pull g) eq]

/-- Extend output scratch on the right. -/
def extend (g : Lab.Gate (A.prod B) (C.prod D)) (V : Lab finiteKit) :
    Lab.Gate (A.prod (B.prod V)) (C.prod (D.prod V)) :=
  (Lab.Gate.assoc ..).symm.trans ((g.prod (.refl _)).trans (.assoc ..))

lemma Heard.extended {g : Lab.Gate (A.prod B) (C.prod D)} {x : State H A} {y a b}
    (h : Heard w d (.fst ..) (push g (x ⊗ₑ y)) (a ⊗ₑ b) c ε)
    (z : State H V) :
    Heard w d (.fst ..) (push (extend g V) (x ⊗ₑ (y ⊗ₑ z))) (a ⊗ₑ (b ⊗ₑ z)) c ε := by
  have hz := (h.right z).rotate (.assoc ..) (.fst ..) (fun _ _ => Iff.rfl)
  rw [push_assoc] at hz
  rwa [extend,push_trans,push_trans,push_assoc_symm,push_prod,push_refl]

def park (g : Lab.Gate (A.prod V) C) (B : Lab finiteKit) :
    Lab.Gate ((A.prod B).prod V) (C.prod B) :=
  (Lab.Gate.assoc ..).trans (((Lab.Gate.refl _).prod (.swap ..)).trans
    ((Lab.Gate.assoc ..).symm.trans (g.prod (.refl _))))

lemma Heard.parked {x} {a : State H A} {b : State H B}
    (h : Heard w d (.snd ..) x (a ⊗ₑ b) c ε)
    (g : Lab.Gate (A.prod V) C) (z : State H V) :
    Heard w d (.snd ..) (push (park g B) (x ⊗ₑ z)) (push g (a ⊗ₑ z) ⊗ₑ b) c ε := by
  have hz := (h.right z).rotate (park g B) (.snd ..) (fun _ _ => Iff.rfl)
  have e : push (park g B) ((a ⊗ₑ b) ⊗ₑ z) = push g (a ⊗ₑ z) ⊗ₑ b := by
    rw [park,push_trans,push_trans,push_trans,push_assoc,push_prod,push_refl,push_swap,
        push_assoc_symm,push_prod,push_refl]
  rwa [e] at hz

end

private def pushed {A B : Lab finiteKit} {H : Geo finiteKit} (e : Lab.Gate A B)
    (x : RayBeam (State H A)) : RayBeam (State H B) where
  point d := push e (x.point d)
  variance := x.variance
  start := by rw [x.start,push_zero]
  ray hs ht := by rw [dist_push,x.ray hs ht]

namespace Regime

variable [RealAPI] [ReadAPI] [StructuralAPI] [PadAPI] [ThermalAPI] [TwiceAPI] [ShellBaseAPI]
variable {ι : Type} [Fintype ι]

private def snowBeam {H : Geo finiteKit} {w} (good : Good H w) (b : Box ι) :
    RayBeam (State H b.noise.lab) where
  point := b.thermal H
  variance := dist 0 (b.thermal H 1) ^ 2
  start := (Thermal_meter_exact good.thermal b).1
  ray hs ht := by rw [(Thermal_meter_exact good.thermal b).2 hs ht,mul_pow,sq_abs]

variable [DecidableEq ι]

theorem Ready.install {q : Regime ι} (h : q.Ready) :
    ∃ R B, ∃ g : Gate q.t ι q.s q.m R B, Works g q.f q.k := by
  obtain ⟨B,i,u,fit⟩ := q.fold
  obtain ⟨R,J,e,hg⟩ := h.second_gate
  obtain ⟨V,p,a,ha⟩ := (Lab.Parts.fpi (fun j => (q.m.box ι j).noise.lab)).exists_pivot q.token
  let bridge := extend e V
  refine ⟨_,B,(i.prod a).trans (park bridge B),?_⟩
  intro prime H P w player T sane bound
  have hs : q.Scene P w T := ⟨h,player,sane,bound⟩
  obtain ⟨v,hv⟩ := hs.shadow
  let tail := RayBeam.pi p (fun j => snowBeam player.good (q.m.box ι j))
  let aux := snowBeam player.good (Twice.box ι q.aux)
  let dest := snowBeam player.good (Twice.box ι R)
  let rest := (dest.tens (0 : RayBeam (State H J))).tens tail
  let mid := pushed bridge (v.tens (aux.tens tail))
  refine ⟨mid.dir,rest.dir,fun {d} hd => ?_⟩
  dsimp only
  erw [mid.dir_ray hd,rest.dir_ray hd,input,push_trans,push_prod,
    ha.tens (fun j => (q.m.box ι j).thermal H d)]
  have first := (hs.first fit hv hd).parked bridge (q.snow H d ⊗ₑ tail.point d)
  have later := (hs.next hg hv hd).extended (tail.point d)
  rw [Heard,add_zero] at first
  exact ⟨first.1,first.2,later⟩

end Regime

theorem proved [RealAPI] [ReadAPI] [StructuralAPI] [PadAPI] [ThermalAPI] [TwiceAPI]
    [ShellBaseAPI] [ShellAPI] : NarrowAPI where
  eventually t ι _ _ _ := by
    have hr : ∀ᶠ m in comap Micro.M atTop, realC ≤ m.lg :=
      (tendsto_log_atTop.comp tendsto_comap).eventually (eventually_ge_atTop _)
    have z : Tendsto Ink.zoom atTop (comap Micro.M atTop) :=
      tendsto_comap_iff.mpr Ink.tendsto_zoom_M
    have large (r : ℝ) : ∀ᶠ s in atTop, r ≤ log s :=
      tendsto_log_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [big, Budget.large (brashM.and (hr.and ShellAPI.fire)),
        z.eventually ShellAPI.fire, Ink.prepared t ι,
        large (t.width ι).C, large (Nat.card ι), large twiceK]
      with s hs hm hz ripe hc hd ht
    intro m hb f k hk
    obtain ⟨hm,hr,hf⟩ := hm m hb
    let q : Regime ι := ⟨t,s,m,f,k,hb,hk,hs,hm,hc,hd⟩
    have ready : q.Ready := ⟨hf,hz,ripe.2 k hk,q.slim_ripe,q.accuracy ht,hr⟩
    exact ready.install

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
