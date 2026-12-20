module

public import OAI.NumberTheory.RankCircuits.SPD.Berth
public import OAI.NumberTheory.RankCircuits.Freeze.Label
public import OAI.NumberTheory.RankCircuits.Marker.Follow
public import OAI.NumberTheory.RankCircuits.NSA.Near

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop


variable (E : Env)

abbrev Wing := Dot E ⊕ Unit
abbrev Port := Dot E ⊕ Wing E
abbrev PortI := fixed (Port E)

abbrev stern : Port E := .inr (.inr ())

/-- Install slots starting from the front, plus a movable distinguished last one. -/
def stdBerth (m b k : ℕ) (fits : E.r + E.r + b + k < m) (pos : 0 < b) :
    Berth (Port E) (Fin m) where
  emb := {
    toFun := Sum.elim (fun i => ⟨i, by omega⟩)
      (Sum.elim (fun i => ⟨E.r+i, by omega⟩) (fun _ => ⟨m-(k+1), by omega⟩))
    inj' := by
      rintro (i|i|i) (j|j|j) <;> simp <;> first | exact Fin.ext | omega
  }
  bank := Finset.univ.map {
    toFun := fun i : Fin b => ⟨E.r+E.r+i, by omega⟩
    inj' := by intro i j; simpa using (@Fin.ext b i j)
  }
  nonempty := Finset.Nonempty.map (Finset.univ_nonempty_iff.mpr ⟨⟨0,pos⟩⟩)
  separate := by
    rintro (i|i|i) <;> simp <;> intros <;> omega

theorem stdBerth_support (m b k : ℕ) (fits pos) (j : Fin m)
    (hj : j ∈ (stdBerth E m b k fits pos).support) : j.val+k < m := by
  rw [Berth.mem_support] at hj
  rcases hj with ⟨(i|i|i),rfl⟩ | h
  · change i.val+_ < _; omega
  · change E.r+i.val+_ < _; omega
  · change m-(k+1)+_ < _; omega
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change E.r+E.r+i.val+_ < _; omega

abbrev bankCount := QN 100
abbrev retireMax := QN 451

private theorem room :
    ★[b := bankCount, k := retireMax, m := markerCount](E.r+E.r+b+k < m ∧ 0 < b) := by
  have : std (E.r:ℝ) + std (E.r:ℝ) + bankCount + retireMax < (markerCount:ℝˢ) := by trop
  have p := QN_pos 100
  standardize with this p
  norm_cast at *

abbrev HBerth : Obj := ★[m := markerCount](Berth (Port E) (Fin m))

def Layout (m b k : ℕ) (p : Berth (Port E) (Fin m)) : Prop :=
  p.bank.card = b ∧
  (∀ j ∈ p.support, j.val+k < m) ∧
  (∀ i, (p.emb (.inl i)).val = i.val) ∧
  (p.emb (stern E)).val + k + 1 = m

@[internal] private def Fits (k : ℕˢ) (p : HBerth E) : Prop :=
  ★[m := markerCount, b := bankCount, c := retireMax](Layout E m b (min k c) p)

private theorem available : ∃ f : ℕˢ ⟶ᵢ HBerth E, ∀ k, Fits E k (f k) := by
  have h := room E
  standardize with h
  rcases h with ⟨fits,pos⟩
  apply Classical.skolem.mp
  intro k
  exact ⟨_, by exact ⟨by simp [stdBerth], stdBerth_support E _ _ _ (by omega) pos, fun _ => rfl,
    by simp [stdBerth,stern]; omega⟩⟩

@[no_expose] def berthMap := (available E).choose

@[internal] def berth (k : ℕˢ) : HBerth E := berthMap E k

private theorem fits (k : ℕˢ) : Fits E k (berth E k) := (available E).choose_spec k

@[internal] def zone (k : ℕˢ) : IPred Marker :=
  ★[p := berth E k](fun j => j ∈ p.support)

@[internal] def slot (k : ℕˢ) : PortI E ⟶ᵢ Marker :=
  ★[p := berth E k](p.emb)

@[internal] def active : Pixel E ⟶ᵢ Marker :=
  ★[p := berth E 0](fun i => p.emb (.inl i))

@[internal] def last (k : ℕˢ) := slot E k (std (stern E))

variable (k : ℕˢ)

theorem slot_active (i : Pixel E) :
    slot E k ★(.inl i) = active E i := by
  have h := fits E k; have h' := fits E 0
  standardize with h h'
  exact Fin.ext ((h.2.2.1 _).trans (h'.2.2.1 _).symm)

theorem slot_zone (i : PortI E) : slot E k i ∈ zone E k := by
  standardize
  exact (Berth.mem_support _).mpr (.inl ⟨i,rfl⟩)

theorem zone_live (h : k ≤ retireMax) (j : Marker) (hj : j ∈ zone E k) :
    hval j + k < markerCount := by
  have f := fits E k
  standardize with h hj f
  rw [min_eq_left h] at f
  exact f.2.1 j hj

theorem last_spec (h : k ≤ retireMax) : hval (last E k) + k + 1 = markerCount := by
  have f := fits E k
  standardize with h f
  rw [min_eq_left h] at f
  exact f.2.2.2

theorem zone_card :
    hcard (ISub (zone E k)) = std (Fintype.card (Port E)) + bankCount := by
  have f := fits E k
  standardize with f
  rw [← f.1, ← Berth.card_support]
  simp

theorem zone_small : (hcard (ISub (zone E k)) : ℝˢ) < Q 101 := by
  have : (hcard (ISub (zone E k)) : ℝˢ) = std (Fintype.card (Port E) : ℝ) + bankCount := by
    rw [zone_card]
    standardize; norm_cast
  trop

abbrev Lights := PortI E ⟶ᵢ ℝˢ
abbrev Pilot := HGL (PortI E) ℝ

@[internal] def install (x : Lights E) : Marker ⟶ᵢ ℝˢ :=
  ★[p := berth E k](p.fill x 0)

@[internal] def balance (x : Lights E) : Marker ⟶ᵢ ℝˢ :=
  ★[p := berth E k](p.balance x)

@[internal] def hoist (g : Pilot E) : HGL Marker ℝ :=
  ★[p := berth E k](p.lift g)

@[simp] theorem install_zero : install E k 0 = 0 := by standardize; simp

@[simp] theorem install_slot (x : Lights E) (i : PortI E) :
    install E k x (slot E k i) = x i := by standardize; simp

theorem install_single (i : PortI E) (s : ℝˢ) :
    install E k (hsingle i s) = hsingle (slot E k i) s := by
  suffices hh : ∀ (n m : Type) [Fintype n] [DecidableEq n] [DecidableEq m]
      (p : Berth n m) (i : n) (s : ℝ),
      p.fill (Pi.single i s) 0 = Pi.single (p.emb i) s by
    standardize; apply hh
  intros n m _ _ _ p i s
  ext j
  by_cases h : j ∈ p.slots
  · obtain ⟨l,rfl⟩ := (p.mem_slots _).mp h; simp [Pi.single_apply]
  · have : j ≠ p.emb i := by rintro rfl; simp at h
    simp [p.fill_rest _ _ h, this]

theorem install_norm (x : Lights E) :
    hvnorm (install E k x) = hvnorm x := by
  standardize
  unfold OAI.NumberTheory.RankCircuits.Grid.vnorm
  simp [dotProduct, ← sq, Berth.sum_fill _ _ _ (· ^ 2) (by simp)]

section
variable (g : Pilot E)

theorem hoist_det : |hdet (hm (hoist E k g))| = 1 := by
  standardize; apply Berth.abs_det_lift

@[simp] theorem hoist_one : hoist E k 1 = 1 := by standardize; simp
@[simp] theorem hoist_inv : hoist E k g⁻¹ = (hoist E k g)⁻¹ := by standardize; simp

theorem hoist_mul (h : Pilot E) : hoist E k (g*h) = hoist E k g * hoist E k h := by
  standardize; simp

@[internal] def flipG {I : Obj} [HIdx I] (a : HGL I ℝ) : HGL I ℝ := ★ᵢ[I](star a)

theorem hoist_star : hoist E k (flipG g) = flipG (hoist E k g) := by
  standardize; exact (Berth.star_lift ..).symm

theorem hoist_trans_install (x : Lights E) :
    hmvec (htrans (hm (hoist E k g))) (install E k x) =
    install E k (hmvec (htrans (hm g)) x) := by
  standardize
  rw [← val_star, Berth.star_lift, ← val_star, Berth.lift_mulVec]

@[internal] def cabin : Hy (GL (Port E) ℝ) := ★(g)

abbrev Fair := NS (cabin E g)

variable {E g}

theorem Fair.inv (h : Fair E g) : Fair E g⁻¹ :=
  h.map' Inv.inv (by fun_prop) (by standardize; rfl)

theorem Fair.mul {a : Pilot E} (h : Fair E g) (ha : Fair E a) : Fair E (g*a) :=
  (h.pair ha).map' (fun p => p.1*p.2) (by fun_prop) (by standardize; rfl)

open scoped Matrix.Norms.Frobenius

theorem Fair.frob (h : Fair E g) : hfrob (hm g) ≼ 1 :=
  (h.map' (fun x => ‖x.val‖) (by fun_prop) (y := hfrob (hm g)) (by standardize; rfl)).bounded

theorem Fair.logdet (h : Fair E g) : hlog (hdet (hm g)) ≼ 1 :=
  (h.map' (fun x => Real.log x.val.det)
    (by fun_prop (disch := exact fun x => GeneralLinearGroup.det_ne_zero x))
    (y := hlog (hdet (hm g))) (by standardize; rfl)).bounded

theorem Fair.low (h : Fair E g) :
    (QS 600).Mod (hfrob (hm (hoist E k g))) := by
  apply hfrob_mod (by trop) (by trop)
  intro i j
  have l : hexp (-hlog (hdet (hm g)) / bankCount) ≼ 1 := by
    have b := ns_real.mpr (show -hlog (hdet (hm g)) / bankCount ≼ 1 by trop [h.logdet])
    apply NS.bounded
    exact b.map' Real.exp Real.continuous_exp (by standardize; rfl)
  have u : |hm (hoist E k g) i j| ≤ Q 1 := by
    have one : 1 ≤ Q 1 := by trop
    have f : hfrob (hm g) ≤ Q 1 := by trop [h.frob]
    have b : hexp (-hlog (hdet (hm g)) / bankCount) ≤ Q 1 := by trop
    have r := fits E k
    standardize with one f b r
    exact Berth.lift_entries _ _ (fun _ _ => (Grid.entry_le_frob ..).trans f)
      one (by unfold Berth.fee; rw [r.1]; exact b) i j
  trop

theorem Fair.hoist (h : Fair E g) : Mild gS (hoist E k g) := by
  have b := h.inv.low k
  rw [hoist_inv] at b
  trop [h.low k]
end

@[internal] def sail (g : Pilot E) : Move := follow (hoist E k g)

theorem realizes_sail {g : Pilot E} (h : Fair E g) :
    Realizes (sail E k g) (wide (hoist E k g)) :=
  realizes_follow (hoist_det ..) (h.hoist k)

theorem balance_sum (x : Lights E) :
    ★[f := balance E k x]((∑ j, f j) = 0) := by standardize; apply Berth.sum_balance

theorem balance_sq (x : Lights E) :
    hvnorm (balance E k x) ^ 2 = hvnorm x ^ 2 + (★((∑ i, x i)) : ℝˢ)^2 / Q 100 := by
  have r := fits E k
  rw [hvnorm_sq,hvnorm_sq,← QN_cast]
  standardize with r
  rw [← r.1]
  simp only [dotProduct, ← sq]
  exact Berth.sq_balance _ _

theorem balance_add (x y : Lights E) : balance E k (x+y) = balance E k x + balance E k y := by
  standardize; apply Berth.balance_add

theorem balance_smul (a : ℝˢ) (x : Lights E) : balance E k (a • x) = a • balance E k x := by
  standardize; apply Berth.balance_smul

@[internal] def eLine {I : Obj} [HIdx I] (x : I ⟶ᵢ ℝˢ) : HGL I ℝ :=
  ★ᵢ[I]((SPD.diagE x).gl)

theorem hoist_eLine (x : Lights E) :
    hoist E k (eLine x) = eLine (balance E k x) := by
  standardize; apply Berth.lift_diagE

theorem balance_out (x : Lights E) {j : Marker} (h : j ∉ zone E k) :
    balance E k x j = 0 := by
  standardize with h; exact Berth.fill_out _ _ _ h

theorem hoist_out (g : Pilot E) {i : Marker} (hi : i ∉ zone E k) (j : Marker) :
    hm (hoist E k g) i j = (1 : HMatrix Marker Marker ℝ) i j := by
  have hh : ∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (p : Berth n m) (g : GL n ℝ) (i j : m), i ∉ p.support →
      (p.lift g).val i j = (1 : Matrix m m ℝ) i j := by
    intros n m _ _ _ _ p a u v h
    rw [Berth.support,Finset.mem_union,not_or] at h
    rw [p.lift_eq,p.glFill_out _ _ h.1,ite_eq_right h.2,Real.exp_zero,one_apply]
  standardize with hi; apply hh; exact hi

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
