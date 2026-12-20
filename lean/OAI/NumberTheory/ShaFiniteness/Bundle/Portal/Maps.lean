module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Scores
import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-!
# Transfer of arrows through relaxation
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace PortalFrame.Pass

variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

variable [R.Sound] [∀ i, (W i).Sound]
variable {p : P.Pass A a c h} {q : P.Pass B b d k}
variable {f : A.obj.Arrow B.obj}


omit [R.Sound] in
private theorem pass_grade (p : P.Pass A a c h) (q : P.Pass B b d k)
    {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (hf : ∀ᶠ i in s.filter, (A i).Fee (B i) (f i) (g i)) (u w) :
    a.deg u + b.deg w ≤
      a.deg (u ⊓ (c.map d f).comap w) + b.deg ((c.map d f).map u ⊔ w) + ↑v := by
  refine le_trans ?_ (BundleFam.relax_grade c d p.fits q.fits p.relax q.relax
    f _ rfl (a := 0) u w ?_)
  · simp
  · exact fun _ _ _ _ => ⟨_, _, s.reads_zero, hg, hf.mono fun i hi => by
      rw [WithBot.coe_zero, add_zero]
      exact hi.grade _ _⟩

theorem Pair.fee (r : p.Pair q)
    {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (hf : ∀ᶠ i in s.filter, (A i).Fee (B i) (f i) (g i)) :
    a.Fee b (c.map d f) v := by
  have e := pass_grade p (show P.Pass (A.prod B) (a.prod b) _ _ from r)
    (f := fun i => (A i).obj.id.prod (f i)) hg (hf.mono fun i hi => by
      have hh := Bundle.Fee.prod ((A i).integral_id) hi
      rw [zero_add] at hh
      exact hh) ⊤ ⊥
  rw [c.map_prod,c.map_id] at e
  simp at e
  have inj : Function.Injective (a.obj.id.prod (c.map d f)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [Obj.Hom.ker_eq_bot.mpr inj] at e
  have eq : (a.obj.id.prod (c.map d f)).range = (c.map d f).graph := by
    apply eq_of_len_eq
    · rintro _ hx
      obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp hx; rfl
    · rw [← Obj.Hom.map_top, Obj.Hom.len_map_of_injective inj, Obj.Hom.len_graph]
      rfl
  rw [eq] at e
  simpa [Bundle.Fee] using e

theorem Pair.integral (r : p.Pair q)
    (hf : ∀ᶠ i in s.filter, (A i).Integral (B i) (f i)) :
    a.Integral b (c.map d f) :=
  r.fee s.reads_zero hf

omit [∀ i, (W i).Sound] in
theorem Pair.sync (r : p.Pair q) {v : V}
    {g : (A.loc v).Arrow (B.loc v)} {g'}
    (hg : (h v).Maps (k v) g g')
    (hf : ∀ᶠ i in s.filter, (A i).Sync (B i) (f i) v (g i)) :
    a.Sync b (c.map d f) v g' := by
  apply Bundle.sync_of_ge
  rw [← c.cut_graph d, ← r.track]
  have he := ((h v).maps_id.prod hg).carries
    (U := fun _ => ⊤)
    (V := fun i => ((A i).prod (B i)).red v (f i).graph)
    (hf.mono fun _ hi x _ => (hi x _).mpr rfl)
  rw [StagePortal.Swing.TLink.sub_top] at he
  rintro ⟨x,y⟩ hxy
  have : g' x = y := (Tower.Hom.mem_graph _).mp hxy
  subst y
  exact he (x := x) trivial

end PortalFrame.Pass

end OAI.NumberTheory.ShaFiniteness
