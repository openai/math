module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Reed

/-!
# Assembly of the packet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter Real

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

namespace Calibration
open Packet

variable {m} (c : m.Calibration)

def packet : Packet where
  sig := m.s
  E := m.E
  σ := m.α
  K := m.K
  τ := m.φ
  ι := m.Wire
  inh := ⟨⟨⟨_, m.pos⟩, ⟨_, m.pos⟩⟩⟩
  F := m.F
  step := m.step
  raw M := (c.scale M).raw M
  fac M := (c.scale M).fac
  D M := pool ℓ M ^ 4
  η := c.η
  l := c.L
  r := m.r
  v := m.vec
  basis := m.basis

lemma d : c.packet.d = m.n ^ 2 := by
  change Fintype.card m.Wire = _
  simp [Wire, sq]

structure Ready (M : ℕ) : Prop where
  cap : budget M ^ 4 ≤ Packet.cap M
  scale : (c.scale M).Good M (c.ε M)
  returns : m.Returns M c.L (c.ε M)
  settled (p j) : 0 ≤ j → m.Settled M p j

lemma ready : ∀ᶠ M in atTop, c.Ready M := by
  filter_upwards [budget_cap, c.good, m.settled_nonneg] with M h g k
  exact ⟨h, g.1, g.2, k⟩

namespace Ready

variable {c} {M : ℕ} {p : Nat.Primes} (h : c.Ready M)
include h

lemma coeff {d x} (s : m.Stamp M 4 d x) : c.packet.Coeff M d x :=
  ⟨s.local_int, s.small.integral, fun σ ↦ (s.small.arch σ).trans h.cap⟩

lemma cross (hp : p ∈ m.s.good) {j} (s : m.Settled M p j) : c.packet.Cross M p j := by
  intro x y z hy hz
  obtain ⟨r, st, tr⟩ := s (Near.of_center hy.1 hz.1)
  obtain ⟨w, a, e, k⟩ := h.scale.pair tr st hp hy hz
  exact ⟨w, h.coeff a, e, k⟩

lemma sparse (hp : p ∈ m.s.good) (b : Ori) : c.packet.Alias M p b := by
  obtain ⟨t, a, e, l⟩ := h.returns p hp b
  refine ⟨t, m.σ ∘ a, fun i ↦ ⟨(l i).1, (l i).2.1⟩, fun i ↦ ?_, ?_⟩
  · change Fin (c.L + 1) at i
    change ‖m.σ (a i) - if i = 0 then 1 else 0‖ ≤ c.η M
    simp only [Fin.ext_iff]
    exact le_trans (l i).2.2 (c.ε_le M)
  intro x y z _ _ hy hz
  obtain ⟨w, f, g⟩ := h.scale.relation e hp hy hz
  exact ⟨w, fun i ↦ ⟨h.coeff (f i).1, (f i).2⟩, g⟩

lemma full : c.packet.Ready M where
  denom_pos := pow_pos (pool_pos _ _) _
  denom_le := by convert pool_cap ℓ M using 1; exact Nat.cast_pow _ _
  fac_pos _ _ _ := exp_pos _
  fac_mesh b x y g :=
    (h.scale.error b x y).trans (sub_le_sub (exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_left g.2 (by positivity)) _)) le_rfl)
  repatch b _ _ _ hx hy hz := by
    obtain ⟨w, s, e, f⟩ := h.scale.repatch b hx hy hz
    exact ⟨w, h.coeff s, e, f⟩
  first hp := h.cross hp (h.settled _ _ (by decide))
  self {x y} g := by
    obtain ⟨p, hp⟩ := (eventually_mem_set.mpr m.cofin).exists
    have z : c.packet.sig.rho p 0 = 1 := m.valid.zero p hp
    have sh : shift x p 0 = x := by simp [shift]
    obtain ⟨w, s, e, f⟩ := h.cross hp (h.settled p 0 le_rfl) x y y g (sh.symm ▸ g)
    rw [sh, z, mul_one] at e
    exact ⟨w, s, e, fun β ↦ by simpa using f β _ (IsConj.refl _)⟩
  alias_pitch b _ hp _ := h.sparse hp b

end Ready

lemma express (p : Nat.Primes) (hp : p ∈ m.s.good) :
    ∀ᶠ M in atTop, c.packet.Express M p := by
  filter_upwards [c.ready, m.paid_dict p hp] with M h k
  intro b i j x y z u hy hz
  change m.T p → ℝ at z
  obtain ⟨a, e, f⟩ := k b i j (fun t ↦ Near.of_shift hy.1 (hz t).1)
  have sh (r) : shift (u i) p (r - i) = u r := by dsimp [u, shift]; push_cast; ring
  obtain ⟨w, l, d⟩ := h.scale.relation (z := z) e hp hy (fun t ↦ by rw [sh]; exact hz t)
  refine ⟨w, fun t ↦ ⟨h.coeff (l t).1, ?_⟩, ?_⟩
  · have hi := (l t).2
    erw [sh, f] at hi
    exact hi
  · intro β φ hc
    change (m.F M).G at β φ
    have hi := d (β * φ ^ i) φ hc
    have eq (r : ℤ) : β * φ ^ i * φ ^ (r - i) = β * φ ^ r := by
      rw [mul_assoc, ← zpow_add, add_sub_cancel]
    simp_rw [eq] at hi
    exact hi

theorem valid : c.packet.Valid where
  dense := m.v.toPlace.denseRange
  has_i := m.i
  sigValid := m.valid
  spectrum := m.spectrum
  cofin := m.cofin
  pnt := by rw [c.d, Nat.cast_pow]; exact m.pnt
  rank {p} _ := by
    rw [c.d]
    exact (m.r_le p).trans (Nat.le_self_pow (by decide) _)
  gram _ := m.gram _
  basis _ := m.basis_eq _
  bounded hp := m.bounded _ hp
  lim := c.tends_η
  ready := c.ready.mono (fun _ h ↦ h.full)
  uniform_fac e he := by
    obtain ⟨δ, hd, h⟩ := c.uniform e he
    exact ⟨δ, hd, h.mono (fun _ g b x y _ ↦ g b x y)⟩
  dictionary {p} hp := by
    filter_upwards [c.ready, c.express p hp, m.settled_prime p hp] with M h k f
    exact ⟨fun j ↦ h.cross hp (f j), k⟩

end Calibration

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
