module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Stage.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Ink

/-!
# The chromatic hammer (equal leg star)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Stage

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open MGL Wall Gale TurnPlan
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig}

private lemma colors (z : WI p) :
    ∃ q : Finset (K p), Separated q 0 ∧ (p.val : ℝ) - 1 ≤ q.card ∧
      ∀ r ∈ q, ∃ n : ℕ, hue (-(z+(n : WI p))) = r := by
  have off : Offers (p.val - 1) (fun x => ∃ n : ℕ, x = -(z+(n : WI p))) := by
    refine Offers.mk (fun i : ZMod p.val => -(z + (i.val : WI p))) Finset.univ (by simp [ZMod.card])
      (fun _ _ => ⟨_,rfl⟩) ?_
    intro i _ j _ ne
    change dist (pitch p _) (pitch p _) = 1
    rw [map_neg,map_neg,map_add,map_add,dist_neg_neg,dist_add_left,map_natCast,map_natCast]
    let f : ZMod p.val →+* Ball p := ZMod.castHom (by simp) _
    simpa only [← map_natCast f, ZMod.natCast_zmod_val] using ball_sep f ne
  obtain ⟨q,h,big,w⟩ := off.prune (sub_pos.mpr (by exact_mod_cast p.prop.one_lt)) 0
  refine ⟨q,h,big,fun r hr => ?_⟩
  obtain ⟨_,⟨n,rfl⟩,e⟩ := w r hr
  exact ⟨_,e⟩

variable {d h H : ℝ} {q : Finset (K p)}

private lemma variation (l : S.Scope p) (w : Sun q 0 h h H H) (le : H < d)
    {v} (hv : v ∈ iDep p d) :
    ∃ y ∈ (Band l w.X).bracket (d-H),
      (∀ s : w.X.Pt, ‖s w.T‖ ≤ Real.exp h → (voice l w.X s).w y ∈ iDep p (d-h)) ∧
      ∀ (s : w.X.Pt) (r : Ball p), s w.T = r → (voice l w.X s).w y = v * keycap p r := by
  have hc := (Band l w.X).incl.w_bracket _ hv
  have norm : ‖liftB l w.X w.T‖ ≤ Real.exp (d-(d-H)) := by
    rw [sub_sub_cancel]; exact liftB_norm _ _ w.outer
  obtain ⟨y,hy,e⟩ := Osc.exists_scale hc (sub_pos.mpr le).le norm
  have m (s) := Osc.scale_map (voice l w.X s) e
  simp only [Osc.Hom.w_back] at m
  refine ⟨_,hy,fun s hs => ?_,fun s r eq => ?_⟩
  · apply (l.field.osc.mem_bracket ..).mpr
    rw [m,liftB_eval _ _ _ _]
    exact Osc.tecla_scale (d:=d) hv (by rwa [sub_sub_cancel])
  · apply l.field.osc.note_inj
    rw [m,liftB_eval _ _ _ _,map_mul,eq,mul_comm]
    refine congrArg _ ?_
    exact (WB.of_teichmuller ..).symm

variable {lo hi : ℝ}

private lemma fuse (w : Sun q 0 h h H H) (big : (p.val : ℝ) - 1 ≤ q.card) (le : lo ≤ hi)
    {f} (hf : Majorant w.X f w.t 0)
    (left : ∀ s : w.X.Pt, ‖s w.T‖ ≤ Real.exp h → lo ≤ f s)
    (right : ∀ (s : w.X.Pt) (a), a ∈ q → ‖s w.T - a‖ ≤ Real.exp (-h) → hi ≤ f s) :
    (lo + (p.val - 1)*hi) / p.val ≤ f w.t := by
  have pos : (0:ℝ) < q.card := by exact_mod_cast w.nonempty.card_pos
  have pp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  let θ : ℝ := q.card / (q.card + 1)
  have hc := w.jensen hf (θ:=θ) ⟨div_pos pos (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩ (by dsimp [θ]; field_simp; ring)
    (fun s _ h => left s h) right
  rw [mul_zero,add_zero] at hc
  refine le_trans ?_ hc
  dsimp [θ]
  field_simp
  nlinarith

/-- Change the i color parameter by k*v*[T], v of depth d. The finite-leg estimate
needs to hold whenever the coefficient increment (divided by v) hits one of the
target residue disks of depth h. -/
lemma hammer (g : a.Stage) {e} (he : e ∈ g.labels) (b) {x} (hx : a.Soft x)
    (i : a.Key) (k z : WI p) {v} (hv : v ∈ iDep p d) (hp : 0 < h) (hd : h < d)
    (le : lo ≤ hi)
    (left : ∀ r ∈ iDep p (d-h), lo ≤ g.raw e b (x + spot i (k*r)))
    (right : ∀ (r : WI p) (n : ℕ), ‖pitch p (z+r+(n : WI p))‖ ≤ Real.exp (-h) →
      hi ≤ g.raw e b (x + spot i (k*(v*r)))) :
    (lo + (p.val - 1)*hi) / p.val ≤ g.raw e b x := by
  obtain ⟨q,sep,big,hue⟩ := colors z
  obtain ⟨H,hH,Hd⟩ := exists_between hd
  obtain ⟨w⟩ := sun sep hp hp hH hH
  obtain ⟨y,hy,grow,form⟩ := variation l w Hd hv
  let r : a.Key → (Band l w.X).W := fun j =>
    if j = i then (Band l w.X).incl.w k * y else 0
  have sr : a.SoftAt (Band l w.X) r := by
    refine ⟨_, sub_pos.mpr Hd,fun j => ?_⟩
    dsimp [r]; split
    · exact Ideal.mul_mem_left _ _ hy
    · exact zero_mem _
  have sx := SoftAt.map (a := a) (Q := l.field.osc) (w := x) hx (Band l w.X).incl
  have hm := g.raw_majorant he b (sx.add sr) w.t
  have back (s) :
      (voice l w.X s).w ∘ ((Band l w.X).incl.w ∘ x + r) =
        x + spot i (k * (voice l w.X s).w y) := by
    funext j
    by_cases h : j = i <;> simp [r,spot,h,Osc.Hom.w_back]
  simp only [back] at hm
  have center : spot i (k * (voice l w.X w.t).w y) = 0 := by
    rw [form w.t 0 w.origin]
    funext j
    simp [spot,keycap]
  rw [← add_zero x, ← center]
  refine fuse w big le hm (fun s hs => left _ (grow s hs)) ?_
  intro s a ha hs
  let u : Ball p := ⟨s w.T,w.small_leg ha hs⟩
  obtain ⟨n,rfl⟩ := hue a ha
  rw [form s u rfl]
  apply right _ n
  have eq : z+keycap p u+(n : WI p) = keycap p u - -(z+(n : WI p)) := by ring
  rw [eq,map_sub,pitch_keycap]
  exact hs

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Stage
