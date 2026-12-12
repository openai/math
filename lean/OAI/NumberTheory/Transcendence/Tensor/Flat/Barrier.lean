module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Compact
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
public import OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifyPrice
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final

/-!
# Robust obstruction with a catalyst

For separating *ordinary* flat prices we use a probe product of
wires. This catalyst is fixed but may be enormous. We adapt the
robust obstruction argument: keep the ℓ¹ error measurement
**before** attaching the catalyst, yet test tensor price **after**
attaching.

* Geometric amplifier on product with componentwise confusability.
* ℓ¹-error tables still controlled after attaching.
* Transport through an upgrade, then attach a probe and test TP
  via profiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Robust
open scoped Classical

section Amplification
variable {X Y : Type} {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → ℂ} {U : Y → ℂ} {r : X → X → Prop}

-- Adapted from Robust.Amplifier.pull.
private lemma amp_pull [Finite Y] {r' : Y → Y → Prop} {w : ℝ}
    (h : Amplifies M U r' w) (e : Embedding L T M U)
    (hr : ∀ x y, r x y → r' (e.f x) (e.f y)) : Amplifies L T r w := by
  intro ε he
  obtain ⟨W, hh⟩ := h he
  refine ⟨W, ?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨a⟩ := hn
  refine ⟨{ U := a.U
            H := a.H
            card := a.card
            place := a.place
            scale := a.scale
            route := ?_ }⟩

  refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
    (fun _ => .rfl)
  · exact fun x x' he => funext fun u => e.inj (congrFun he u)
  · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
  · exact fun _ => forall_congr' fun _ => e.good _
  · intro y hy
    choose x hx using fun u => e.covers _ (hy u)
    exact ⟨x, funext hx⟩
  · exact fun _ _ h u => hr _ _ (h u)

abbrev conf (T : X → ℂ) := Confusable (fun x => T x ≠ 0)

abbrev coupled (T : X → ℂ) (U : Y → ℂ) (x y : X × Y) :=
  conf T x.1 y.1 ∧ conf U x.2 y.2

private lemma sim {b : Book} (e : Embedding L T b.layout b.tensor) {x y}
    (h : conf T x y) : ∀ i, (b.lab i).tensor (e.f x i - e.f y i) ≠ 0 := by
  apply (b.tensor_ne_zero (e.f x-e.f y)).mp
  refine b.similar_of_confusable _ _ ?_
  exact h.imp (congrArg e.f) (fun p => ⟨(e.good _).mp p.1, (e.good _).mp p.2⟩)

lemma amp_prod {p q : ℝ} (ht : IsTarget L T p) (hu : IsTarget M U q) :
    Amplifies (L.prod M) (tmul T U) (coupled T U) (p + q) := by
  obtain ⟨a, rfl, ⟨e⟩⟩ := Book.Representable.of_target ht
  obtain ⟨b, rfl, ⟨d⟩⟩ := Book.Representable.of_target hu

  let c : Book := { I := a.I ⊕ b.I, lab := Sum.elim a.lab b.lab }
  rw [show a.cost + b.cost = c.cost by simp [Book.cost, c, Fintype.sum_sum_type]]
  intro ε he
  refine amp_pull (L := L.prod M) (T := tmul T U) c.amplifies
    { f := fun x => Sum.rec (e.f x.1) (d.f x.2)
      inj := fun _ _ h => Prod.ext (e.inj (funext fun i => congrFun h (.inl i)))
        (d.inj (funext fun i => congrFun h (.inr i)))
      loc := fun s _ _ h => Sum.rec (e.loc s h.1) (d.loc s h.2)
      good := ?_
      covers := ?_ } ?_ he
  · rintro ⟨x, y⟩
    rw [tmul_apply, mul_ne_zero_iff, e.good, d.good, a.tensor_ne_zero, b.tensor_ne_zero, c.tensor_ne_zero]
    exact ⟨fun h => Sum.rec h.1 h.2, fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩
  · intro z hz
    rw [c.tensor_ne_zero] at hz
    obtain ⟨x, hx⟩ := e.covers (fun i => z (.inl i))
      ((a.tensor_ne_zero _).mpr fun i => hz (.inl i))
    obtain ⟨y, hy⟩ := d.covers (fun i => z (.inr i))
      ((b.tensor_ne_zero _).mpr fun i => hz (.inr i))
    exact ⟨(x, y), funext (Sum.rec (fun i => congrFun hx i) (fun i => congrFun hy i))⟩
  · intro x y h
    exact (c.tensor_ne_zero _).mpr (Sum.rec (sim e h.1) (sim d h.2))

/-- Zero padding / duplication of controlled split tables. Only pay
the weights on the original table, provided code collisions
on active outputs are still covered by confusability. -/
lemma controlled_copy {n : ℕ} {b d : ℤ} {Z D : X → ℂ}
    (h : (Table.splitTable T Z D n b d).Controlled r)
    [Finite Y] {Z' D' : Y → ℂ} {s : Y → Y → Prop} (f : Y → X) (P : Y → Prop)
    (ha : ∀ y, P y → U y = T (f y) ∧ Z' y = Z (f y) ∧ D' y = D (f y))
    (hz : ∀ y, ¬ P y → U y = 0 ∧ Z' y = 0 ∧ D' y = 0)
    (hs : ∀ x y, P x → P y → r (f x) (f y) → s x y)
    (hre : ∀ y, s y y) : (Table.splitTable U Z' D' n b d).Controlled s := by
  obtain ⟨C, _, code, w, hc, hp, hw, ht⟩ := h
  let := Fintype.ofFinite Y
  refine ⟨C ⊕ Y, inferInstance,
    fun y => if P y then .inl (code (f y)) else .inr y,
    fun i => Sum.elim (w i) (fun _ => 0), ?_, fun i => Sum.rec (hp i) (fun _ => le_rfl), ?_, ?_⟩
  · intro x y he
    dsimp only at he
    split at he <;> split at he
    · exact hs _ _ ‹_› ‹_› (hc _ _ (Sum.inl.inj he))
    · contradiction
    · contradiction
    · rw [Sum.inr.inj he]
      exact hre _

  · intro i y
    dsimp only
    split
    · rename_i hy
      have := hw i (f y)
      cases i
      · simpa [Table.splitTable_unmarked, ha y hy] using this
      · simpa [Table.splitTable_marked, ha y hy] using this
    · rename_i hy
      cases i <;> simp [Table.splitTable_unmarked, Table.splitTable_marked, hz y hy]
  · intro i
    cases i
    · simpa [Fintype.sum_sum_type, Table.splitTable] using ht false
    · simpa [Fintype.sum_sum_type, Table.splitTable] using ht true

variable {n : ℕ}

def attach (U : Y → ℂ) (Z : (Fin n → X) → ℂ) (x : Fin n → X × Y) :=
  Z (Prod.fst ∘ x) * tpow U n (Prod.snd ∘ x)

lemma attach_div {q : ℝ} (hu : IsTarget M U q) {Z : (Fin n → X) → ℂ} {b : ℤ}
    (h : ∀ x, DivBy (Z x) b) (x) : DivBy (attach U Z x) b := by
  unfold attach
  rcases (hu.pow n).zero_or_one (Prod.snd ∘ x) with e|e
  · rw [e, mul_zero]
    exact DivBy.zero _
  · rw [e, mul_one]
    exact h _

lemma coupled_good (x y) (hx : tmul T U x ≠ 0) (hy : tmul T U y ≠ 0) :
    coupled T U x y := by
  rw [tmul_apply, mul_ne_zero_iff] at hx hy
  exact ⟨.inr ⟨hx.1, hy.1⟩, .inr ⟨hx.2, hy.2⟩⟩

variable [Fintype X] [Fintype Y]

theorem forbid_catalytic [BlockObstruction] {p q : ℝ}
    (ht : IsTarget L T p) (hu : IsTarget M U q)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP ((L.prod M).pow n) (attach U Z) ((p + q-g) * n) →
      TP ((L.prod M).pow n) (attach U D) ((p + q + h) * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) → (∀ x, DivBy (D x) (v * n)) →
      ∑ x, ‖tpow T n x - Z x - D x‖ ≤ ((2:ℝ) ^ n)⁻¹ → False := by
  filter_upwards [not_ready_of_discount (ht.prod hu) (ht.prod hu).tp (amp_prod ht hu)
    coupled_good hg hh hgap] with n hn
  intro Z D hz hd hv hw he
  refine hn _ _ hz hd (attach_div hu hv) (attach_div hu hw) (Table.Controlled.ready ?_)

  have eq : tpow (tmul T U) n = attach U (tpow T n) := by
    funext
    simp [attach, Finset.prod_mul_distrib]
  rw [eq]
  refine controlled_copy (Table.splitTable_controlled _ _ _ _ _ _ (ht.pow n).zero_or_one he)
    (fun x => Prod.fst ∘ x) (fun x => tpow U n (Prod.snd ∘ x) ≠ 0)
    ?_ ?_ ?_ (fun _ _ => ⟨.inl rfl, .inl rfl⟩)
  · intro y hy
    unfold attach
    rw [((hu.pow n).zero_or_one _).resolve_left hy, mul_one, mul_one, mul_one]
    exact ⟨rfl, rfl, rfl⟩
  · intro y hy
    unfold attach
    rw [not_not.mp hy, mul_zero, mul_zero, mul_zero]
    exact ⟨rfl, rfl, rfl⟩
  · intro x y hx hy hr i
    refine ⟨?_, .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩⟩
    rcases hr with heq|⟨h₁, h₂⟩
    · exact .inl (congrFun heq i)
    · exact .inr ⟨tpi_ne_zero.mp h₁ i, tpi_ne_zero.mp h₂ i⟩

end Amplification

namespace Reso

variable {A B : Reso} {p b : ℝ}

namespace Relay
variable (r : Relay A B p b)

def sendTo (f : A.X → ℂ) : B.X → ℂ :=
  fun y => ∑ x, f x * r.k (x, y)


variable {f : A.X → ℂ}

lemma send_div {d : ℤ} (h : ∀ x, DivBy (f x) d) (y) : DivBy (r.sendTo f y) d := by
  refine DivBy.sum (fun x _ => ?_)
  rw [← add_zero d]
  apply (h x).mul
  obtain ⟨c, hc⟩ := r.int (x, y)
  exact ⟨c, by rw [zpow_zero, one_mul]; exact hc.symm⟩

lemma send_error (Z D : A.X → ℂ) :
    ∑ y, ‖B.T y - r.sendTo Z y - r.sendTo D y‖ ≤
      (∑ x, ‖A.T x - Z x - D x‖) * 2 ^ b := by
  simp_rw [← r.send, sendTo, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Gives.sum_amp r (fun x => A.T x - Z x - D x)

lemma send_price {v : Profile} (hv : v.Good) {q : ℝ} (h : v.ρ A.L f ≤ 2 ^ q) :
    v.ρ B.L (r.sendTo f) ≤ 2 ^ (q + p) := by
  let a := {A with T := f}
  let c := {B with T := r.sendTo f}
  have g : a.Gives c p b := ⟨⟨r.k, r.int, r.budget, r.amp, fun _ => rfl⟩⟩
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact (g.price_le hv).trans (mul_le_mul_of_nonneg_right h (by positivity))

end Relay

def wires (W : Wires Plane) : Reso where
  X := W.Index
  fin := Fintype.ofFinite _
  L := W.layout
  T := W.tensor ℂ

abbrev catalyst (W : Wires Plane) := (wires W).mul (wires W)

lemma catalyst_target (W : Wires Plane) :
    IsTarget (catalyst W).L (catalyst W).T (2 * W.cost) := by
  rw [two_mul]
  exact W.isTarget.prod W.isTarget

lemma catalyst_price (W : Wires Plane) (v : Profile) :
    (catalyst W).price v = 2 ^ (2 * (W.cost - v.defect W)) := by
  have hw : (wires W).price v = 2 ^ (W.cost - v.defect W) := v.wires W
  rw [catalyst, price_mul, hw, two_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]

/-- A price including the compensating term twice catalyst defect. -/
def Fair (A : Reso) (W : Wires Plane) (n : ℕ) (q : ℝ) (f : (Fin n → A.X) → ℂ) : Prop :=
  ∀ v : Profile, v.Good → v.ρ (A.L.pow n) f ≤ 2 ^ ((q + 2 * v.defect W) * n)

variable {W : Wires Plane} {n : ℕ} {q : ℝ} {f : (Fin n → A.X) → ℂ}

lemma Fair.send (h : A.Fair W n q f)
    (r : Relay (A.pow n) (B.pow n) (p * n) b) :
    B.Fair W n (q + p) (r.sendTo f) := by
  intro v hv
  rw [add_right_comm q, add_mul]
  exact r.send_price hv (h v hv)

lemma Fair.tp [TPComplete] (h : A.Fair W n q f) :
    TP ((A.L.prod (catalyst W).L).pow n) (attach (catalyst W).T f)
      ((q + 2 * W.cost) * n) := by
  have htp : TP ((A.L.pow n).prod ((catalyst W).L.pow n))
      (tmul f (tpow (catalyst W).T n)) ((q + 2 * W.cost) * n) := by
    refine TPComplete.of_profiles (fun v hv => ?_)
    rw [v.mul]
    change _ * ((catalyst W).pow n).price v ≤ _
    rw [price_pow_eq (catalyst_price ..)]
    refine (mul_le_mul_of_nonneg_right (h v hv) (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (congrArg ((2:ℝ) ^ ·) (by ring))
  exact htp.pull (f := fun x => (Prod.fst ∘ x, Prod.snd ∘ x))
    (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩)

/-- Obstruction for relayable targets. -/
theorem barrier [BlockObstruction] [TPComplete] (W : Wires Plane)
    (ha : A.Ready p b)
    {u v : ℕ} {g h ε : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (he : 0 < ε)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      A.Fair W n (p-g-ε) Z → A.Fair W n (p + h-ε) D →
      (∀ x, DivBy (Z x) (-↑(u * n))) → (∀ x, DivBy (D x) (v * n)) →
      ∑ x, ‖tpow A.T n x - Z x - D x‖ ≤ (2:ℝ) ^ (-(b + 1) * n) → False := by
  obtain ⟨B, s, hdone, gives⟩ := ha ε he

  filter_upwards [gives, forbid_catalytic hdone.1 (catalyst_target W) hg hh hgap] with n hn no
  obtain ⟨r⟩ := hn
  intro Z D hZ hD hv hw herr
  refine no (r.sendTo Z) (r.sendTo D)
    ((hZ.send r).tp.mono (le_of_eq (by ring)))
    ((hD.send r).tp.mono (le_of_eq (by ring)))
    (r.send_div hv) (r.send_div hw)
    ((r.send_error Z D).trans ((mul_le_mul_of_nonneg_right herr (by positivity)).trans ?_))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show -(b + 1) * n + b * n = -(n:ℝ) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]

end Reso
end OAI.NumberTheory.Transcendence.Tensor.Flat
