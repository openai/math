module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights

/-!
# Morning eligibility at badge widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace KH

open Supply Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {D : Daylight S} {a : ℚ} {g : Face} {j : ℕ} {T : I → Terrain l y}
  {φ : Fleck (fun i => (T i).venue) j}

namespace Morning

lemma pos (h : Morning D U T g φ a) : 0 < a := h.1

lemma slots (h : Morning D U T g φ a) : g.slots = {j} := h.2.1

lemma ordinary (h : Morning D U T g φ a) : (y j).Ordinary := h.2.2.1

lemma lift (h : Morning D U T g φ a) :
    ∃ a', a < a' ∧ Morning D U T g φ a' := by
  obtain ⟨p,s,o,n,x,K,R,f,c,t,r,v,z⟩ := h
  obtain ⟨a',za,z⟩ := exists_rat_btwn z
  have ha : a < a' := by exact_mod_cast za
  exact ⟨a',ha,p.trans ha,s,o,n,x,K,R,f,c,t,r,v,z⟩

lemma pull (h : Morning D U T g φ a) {J : Type} {V : UFrame J}
    {r : J → I} (t : Tendsto r V.f U.f) :
    Morning D V (T ∘ r) g (φ.reindex r) a := by
  obtain ⟨p,s,o,n,x,K,R,⟨f,u,z,q⟩,c,k⟩ := h
  exact ⟨p,s,o,n,x,K,R,⟨f,u,z,t.eventually q⟩,c,t.eventually k.1,k.2⟩

lemma epoch (h : Morning D U T g φ a) (e : U.Epoch) :
    ∀ᶠ i in U.f, Morning D (e.inn i) T g φ a := by
  obtain ⟨p,s,o,n,x,K,R,⟨f,u,z,q⟩,c,k⟩ := h
  have i := e.eventually_iff.mp q
  have j := e.eventually_iff.mp k.1
  exact (i.and j).mono fun _ h => ⟨p,s,o,n,x,K,R,⟨f,u,z,h.1⟩,c,h.2,k.2⟩

end Morning

lemma slots_width {A : Badges} (e : A.face ⊆ g)
    (w : g.White A.width) : A.slots = g.slots := by
  apply Finset.Subset.antisymm
  · intro j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨b.col,e (Finset.mem_image_of_mem _ hb),rfl⟩
  · intro i hi
    obtain ⟨c,pos⟩ := w.positive i hi
    by_contra nj
    apply pos.ne'
    exact Finset.sum_eq_zero fun _ hb => ite_eq_right fun a =>
      nj (Finset.mem_image.mpr ⟨_,hb,congrArg Prod.fst a⟩)

lemma cap_width {A : Badges} (e : A.face ⊆ g) (a : ℚ) :
    (XP.cap g a A.width : ℝ) = (a : ℝ) * ∑ b ∈ A, (b.q : ℝ) := by
  unfold XP.cap
  have : ∑ c ∈ g, A.width c = ∑ b ∈ A, b.q := by
    unfold Badges.width
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b hb => by
      have h := e (Finset.mem_image_of_mem _ hb)
      simp [Badge.width,h]
  simp [this]


lemma Morning.morn {A : Badges} {z : I → Badge → ℕ} {t : Terrain l y}
    (h : Morning D U T g φ a)
    (on : Terrain.On U g A z) (mild : ∀ b ∈ A, b.exp < 1)
    (climate : Terrain.Climate U A.face T t)
    {y₀} (live : XP.Live g a A.width y₀) :
    ∃ e : ℝ, y₀ < e ∧ D.Morn U T t z A φ e := by
  obtain ⟨_,s,o,n,x,K,R,f,c,k,p,v,gap⟩ := h
  have slots := (slots_width on.face live.white).trans s
  refine ⟨_,?_,climate,on.flight,o,slots,mild,n,x,K,R,f,c,?_,p,v,le_rfl⟩
  · apply lt_of_le_of_lt (Rat.cast_le.mpr live.le)
    rw [cap_width on.face]
    have n : A.Nonempty := Finset.image_nonempty.mp (show A.slots.Nonempty by simp [slots])
    exact mul_lt_mul_of_pos_right gap (Finset.sum_pos (fun b _ => by exact_mod_cast b.pos) n)
  · intro b hb
    exact c.1.isClosed.mem_of_tendsto (climate.colors _ (Finset.mem_image_of_mem _ hb))
      (k.mono fun _ h => h _ (on.face (Finset.mem_image_of_mem _ hb)))

end KH
end OAI.NumberTheory.Langlands.LatticeModifications
