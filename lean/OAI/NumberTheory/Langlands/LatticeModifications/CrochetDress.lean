module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Struck

/-!
# Dress the struck desk in the halo stock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Step

open Gauge _root_.OAI.NumberTheory.Langlands.Witt

lemma kilt_bias (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    {n : ℕ} {E : Type} (s : Step n E) (rank : s.rank = 1) :
    bias p A (bump s.factor s.headFin) = s.asc.diag (Laurent.pu p A) := by
  classical
  apply matrix_injective
  funext e
  rw [matrix_bias, matrix_diag]
  congr 1
  ext i
  simp [bump,headFin,asc,rank,Fin.ext_iff]
  split
  · simp [Laurent.pz]
  · simp

end Step

namespace Wall.Shape

open AG _root_.CategoryTheory Cable _root_.OAI.NumberTheory.Langlands.Witt Step

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}

lemma Halo.jump_extrudes {i : R.I} {j : (S.profile i).Panel}
    (H : S.Halo ⟨i,j⟩ G) (rank : S.RankOne)
    {A : R.Alg} [PerfectRing A R.p] (x : X A) :
    (S.profile i).Extrudes j (H.v x) ((S.profile i).nock j (H.jump x)) := by
  have r := S.fringeStep_rank ⟨i,j⟩ rank
  refine ⟨Gauge.teichLift R.p (H.rot x), ?_,1,?_⟩
  · rw [jump,Gauge.jump,kilt_bias _ _ _ r]
    rfl
  intro i'
  rw [Units.val_one,one_mul]
  change Gauge.matrix (Gauge.map WittVector.constantCoeff (Gauge.teichLift R.p (H.rot x)))
    ((S.profile i).step j).factor i' ((S.profile i).step j).headFin = _
  rw [Gauge.red_teichLift]
  exact kilt_column _ r _ _ (H.biorthogonal x) i'

variable {ℓ : ℕ∞} {f : X ⟶ S.atlas ℓ} (F : G.Map (S.gd ℓ) f)
  {i : R.I} {u : Option (S.profile i).Aux} (d : (S.profile i).Desk u)

open Classical in
private lemma lane_shop (l : ((S.profile i).spec u).Lane)
    {a} (b : Stock F a 1)
    (ha : ((S.harness i d).pull (canopy.highMap F)).socket l = a) :
    ∃ s : Shop F i d 1, s.cost = b.cost ∧
      (∀ {A : R.Alg} [PerfectRing A R.p] (x : X A) (k),
        s.matrix x k = if l = k then b.matrix x else 1) := by
  subst a
  let s : Shop F i d 1 := ⟨Function.update (fun _ => 1) l b⟩
  have hl : s.lane l = b := by simp [s]
  have hn (k) (h : k ≠ l) : s.lane k = 1 := by simp [s,h]
  refine ⟨s,?_,?_⟩
  · rw [Shop.cost, Fintype.sum_eq_single l, hl]
    intro k hk
    rw [hn k hk]
    rfl
  · intro A _ x k
    rw [Shop.matrix]
    by_cases h : l = k
    · subst k; rw [hl,ite_eq_left rfl]
    · rw [hn k (Ne.symm h),ite_eq_right h]; rfl

private lemma inl_socket (j : (S.profile i).Leg) :
    ((S.harness i ((S.profile i).struck (.inl j))).pull (canopy.highMap F)).socket
      ((S.profile i).step (.inl j)).down =
      (S.flightSocket ⟨i,.inl j⟩).pull (canopy.highMap F) := by
  unfold flightSocket
  change _ = Socket.pull (if ((S.profile i).step (.inl j)).down then _ else _) _
  rw [Profile.struck]
  cases ((S.profile i).step (.inl j)).down <;> rfl

/-- A shop with the halo modification in the struck lane. -/
lemma Halo.dress {j : (S.profile i).Panel} (H : S.Halo ⟨i,j⟩ G) (rank : S.RankOne) (l : 1 ≤ ℓ)
    (flies : H.Flies (F.trans (S.forgetMap l)).arr) :
    ∃ s : Shop F i ((S.profile i).struck j) 1, s.cost = H.charge.line.cls ∧
      (∀ {A : R.Alg} [PerfectRing A R.p] (x : X A),
        (S.profile i).Extrudes j (H.v x) (s.matrix x)) := by
  cases j with
  | inl j =>
    obtain ⟨s,hc,hm⟩ := lane_shop F _ _ (H.kiltStock l F flies rank) (inl_socket F j)
    refine ⟨s,hc,?_⟩
    intro A _ x
    have e : s.matrix x = (S.profile i).nock _ (H.jump x) :=
      funext fun k => hm x k
    rw [e]
    exact H.jump_extrudes rank x
  | inr j =>
    obtain ⟨s,hc,hm⟩ := lane_shop F ((S.profile i).struck (.inr j)) ()
      (H.kiltStock l F flies rank) rfl
    refine ⟨s,hc,?_⟩
    intro A _ x
    have e : s.matrix x = (S.profile i).nock _ (H.jump x) := by
      funext k
      cases k
      rw [hm, ite_eq_left rfl]
      rfl
    rw [e]
    exact H.jump_extrudes rank x

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
