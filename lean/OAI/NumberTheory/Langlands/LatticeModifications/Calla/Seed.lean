module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights

/-!
# Plant from an actual receipt candle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Filigree Wall Supply KH Filter
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {W : WireSys B.N} {turn : W.Emb o.sys} {D : Daylight S}

structure Plant.Nice (p : Plant o l W y) (D : Daylight S) (q : ℚ) : Prop
    extends p.Valid where
  serves : ∀ {A : Badges} {a : ℚ}, A.face ⊆ p.f → XP.Live p.f q A.width a →
    0 < a → A.Nonempty ∧ p.Live D a A

abbrev cut (turn : W.Emb o.sys) (t : Terrain l y) (f : Face) (j : ℕ) (m : Sprig g)
    (pose : (t.venue.quake j).String false) : Plant o l W y :=
  ⟨turn, j, t, f, m.blot, pose⟩

omit [GenericKit] in
private lemma volume {f : Face} {A : Badges} (sub : A.face ⊆ f) :
    ∑ i ∈ f, A.width i = ∑ b ∈ A, b.q := by
  unfold Badges.width Badge.width
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := sub (Finset.mem_image_of_mem Badge.col hb)
  simp [this]

lemma seed (turn : W.Emb o.sys) {I : Type} {U : UFrame I} {m : Sprig g} {q}
    (fits : Terrain.Fits f t)
    (h : Morning D U (fun _ => t) f (m.fleck _ j) q) :
    ∃ pose, m.onYear t j = some pose ∧ (cut turn t f j m pose).Nice D q := by
  obtain ⟨pq,slots,ord,h⟩ := h
  have native := h.1
  -- It is the light/rate witness (last conjunct) we need now.
  repeat have h := And.right h
  obtain ⟨x,K,R,dawn,k,colors,r,w,day⟩ := h
  obtain ⟨d,pd,near⟩ := dawn.near
  obtain ⟨i,pose,eqn,synch⟩ := near.exists
  let p := cut turn t f j m pose
  have op : p.Opens x := ⟨dawn.reads,d,pd,synch⟩
  refine ⟨pose,eqn,⟨slots,fits,ord,native,x,op⟩,?_⟩
  intro A a sub live pos
  have size : a ≤ q * ∑ b ∈ A, b.q := by
    rw [← volume (f := p.f) sub]
    exact live.le
  have pos' := pos.trans_le size
  have vol : 0 < ∑ b ∈ A, b.q := pos_of_mul_pos_right pos' pq.le
  have ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => by simp [e] at vol
  refine ⟨ne,x,K,R,op,k,colors.exists.choose_spec,r,w,?_⟩
  calc (a : ℝ)
      ≤ q * ∑ b ∈ A, (b.q : ℝ) := by exact_mod_cast size
    _ < _ := mul_lt_mul_of_pos_right day (by exact_mod_cast vol)

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
