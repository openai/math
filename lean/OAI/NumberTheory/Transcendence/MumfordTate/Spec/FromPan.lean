module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanSplit
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IDefs
import OAI.NumberTheory.Transcendence.Curves.Integrals.PathDeriv
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj

/-! Obtain the weight-zero setting for Hodge loci from a pure variation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix Patch H.VHS Module Filter Topology

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}

variable {x : DOpen f}

private lemma rank (h : PureFor X w B) (γ : πpath a x) (p : ℤ) :
    finrank ℂ (X.F (.hod x γ) p) = finrank ℂ (X.F (.hod a (.refl _)) p) := by
  let tr : PathFn a (Filtration n) := fun y q => X.F (.hod y q)
  refine PathFn.constant (F := fun _ q => finrank ℂ (tr q p)) ?_ (γ := γ)
  intro y q
  obtain ⟨F,U,hU,hF,hq⟩ := h.horizontal y q
  have hc : Continues tr q (fun z => F z.val) :=
    ⟨U,hU, fun _ _ hz => hq _ _ (Set.range_subset_iff.mpr hz)⟩
  apply (hc.comp (fun f => finrank ℂ (f p))).congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    ((hF.rank p).and ((slide_of_horizontal hF).lsc p))] with z hz
  rw [← hc.self]
  exact le_antisymm hz.1 hz.2


lemma PureFor.pairing (h : PureFor X 0 B) :
    ∃ D : Pairing n, D.Q = B ∧ ∀ x γ, D.Pure (X.F (.hod x γ)) := by
  have ho := (h.mhs a (.refl _)).opposed
  obtain ⟨i,hi⟩ := ho.topF
  obtain ⟨j,hj⟩ := ho.botF
  have s := h.still (.refl _)
  refine ⟨⟨B,s.herm,s.polar.isUnit,i.natAbs + j.natAbs⟩, rfl, fun y γ => ?_⟩
  refine ⟨?_, X.anti_F _, ?_, ?_, ?_, ?_, (h.still γ).pos⟩
  · change Bᵀ = B
    rw [← s.polar.isHom.rat.conjTranspose_eq, s.herm.eq]
  · have eq : X.F (.hod y γ) i = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [rank h, hi, finrank_top])
    exact top_unique (eq.ge.trans (X.anti_F _ (by dsimp; omega)))
  · have eq : X.F (.hod y γ) j = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [rank h, hj, finrank_bot])
    exact bot_unique ((X.anti_F _ (by dsimp; omega)).trans eq.le)
  · intro p
    have c := (h.still γ).compl p
    rw [zero_add] at c
    exact c
  · intro p x y hx hy
    exact ((h.still γ).mem_F_iff _ _).mp hy x (by rw [zero_add, sub_sub_cancel]; exact hx)


abbrev wheel (X : V.Pan n) (p : Nat.Primes) (δ : πpath a a) :=
  X.T (.et p (V.loop δ))


variable (p : Nat.Primes) (δ : πpath a a)

lemma PureFor.wheel_int (h : PureFor X w B) (i j : n) :
    ∃ k : ℤ, ↑k = (wheel X p δ).val i j := by
  obtain ⟨g, hg⟩ := h.loop_int p δ
  rw [wheel, ← hg]
  exact ⟨g.val i j, rfl⟩

lemma PureFor.wheel_rat (h : PureFor X w B) :
    IsRationalPoint ℚ (wheel X p δ).val := by
  refine isRationalPoint_matrix_iff.mpr fun i j => ?_
  obtain ⟨k,hk⟩ := h.wheel_int p δ i j
  rw [← hk]
  intro σ _
  exact map_intCast σ k

lemma PureFor.wheel_hom (h : PureFor X w B) (γ : πpath a x) :
    (frame X (δ.trans γ)).IsHom (frame X γ) (wheel X p δ).val :=
  ⟨h.wheel_rat p δ, isRationalPoint_top _, fun t => congrArg Units.val (h.loop_hod p δ x γ t)⟩


def LoopLaw (V : View f a) : Prop :=
  ∀ δ ε, V.loop (Path.Homotopic.Quotient.trans δ ε) = V.loop ε * V.loop δ

lemma PureFor.obs (h : PureFor X 0 B) (hV : LoopLaw V) :
    ∃ Z : Obs a n, Z.F = fun x γ => X.F (.hod x γ) := by
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨D, rfl, hD⟩ := h.pairing
  refine ⟨{
    B := D
    rat := (h.still (.refl _)).polar.isHom.rat
    F := _
    pure := hD
    horiz := h.horizontal
    mon := wheel X l
    compose := by intros; rw [wheel, hV, h.et.mul]
    integral := fun q => h.wheel_int l q
    isometry := h.loop_isom l
    equiv := ?_
  }, rfl⟩
  intro q x γ k v
  have e := (h.wheel_hom l q γ).comap_F_of_mono (h.still _).mhs.exhausts
    (mulVec_injective_iff_isUnit.mpr (wheel X l q).isUnit) k
  exact SetLike.ext_iff.mp e.symm v

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
