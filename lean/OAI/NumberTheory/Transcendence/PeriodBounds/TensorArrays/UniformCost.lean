module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Uniform

/-!
# Paying uniformly for presentations

If the output-register dimension has the obvious necessary bound at *all*
indices, uniform syntax has exactly the same semantic image as syntax
controlled along the ultrafilter.

Building on and adapting (modified code) from TensorArrays.Slate and PeriodBounds.OperatorBounds.Presentations, PeriodBounds.OperatorBounds.ResourceBounds;
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Filter

lemma Clay.Thin.positive {c : Clay} (h : c.Thin) : c.Positive :=
  fun i => (h i).choose

lemma Covers.reg {ι : Type} (X : Reg ι) : Covers X.bulk X :=
  ⟨1,fun i => by rw [one_mul]; exact le_rfl⟩

namespace Bound

variable {r d L M : ℝ} {k l : ℕ} {c : Clay}

lemma one_le (b : Bound r d L k c) : 1 ≤ L :=
  have h : c.sites.Nonempty := Finset.insert_nonempty ..
  le_trans (by exact_mod_cast Finset.card_pos.mpr h) b.sites

lemma mono (b : Bound r d L k c) (hr : 0 < r) (hd : 0 < d)
    (h : L ≤ M) (g : k ≤ l) : Bound r d M l c where
  rad := b.rad.trans (by gcongr)
  sites := b.sites.trans h
  size := b.size.trans (by gcongr)
  number := b.number.trans (mul_le_mul h
    (pow_le_pow_right₀ (le_max_left ..) g) (by positivity)
    ((zero_le_one.trans b.one_le).trans h))

end Bound

variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι} {X : Frame ι}
    {p : ∀ i, Tablet (X i)} {c : ι → Clay}

lemma Funded.covers (f : Funded m d X p) : Covers d X := by
  obtain ⟨L,k,h⟩ := f
  exact ⟨L,fun i => ((p i).pp.dim_le_size.trans ((p i).pack_size _)).trans (h i).size⟩

lemma FitsClay.of_bound (field : ∀ i, (c i).Over m.K)
    {L k} (h : ∀ᶠ i in m.U, Bound (m.step i) (d i) L k (c i)) :
    FitsClay m d c := by
  refine ⟨⟨?_,?_⟩,⟨L,h.mono fun i hi => (div_le_iff₀ (d.pos i)).mpr hi.size⟩,?_,field⟩
  · exact (m.step_eps _).mp ⟨L,h.mono fun i hi => (div_le_iff₀ (m.step_pos i)).mpr hi.rad⟩
  · refine ⟨⌈L⌉₊,h.mono fun i hi => ?_⟩
    change (c i).stack.portLayout.sites.card ≤ _
    rw [Clay.stack_sites]
    exact Nat.cast_le.mp (hi.sites.trans (Nat.le_ceil _))
  · apply (ChargeScale.Polyn.const 1).max
    refine ChargeScale.Polyn.of_pow (C := L) (k := k) ?_
    filter_upwards [h, m.step_grows.eventually (eventually_ge_atTop 1)] with i hi hi'
    simpa only [max_eq_right hi'] using hi.number

lemma Funded.tray (f : Funded m d X p) (g : ∀ i, (p i).Over m.K) : Tray m d X p :=
  let ⟨_,_,h⟩ := f
  ⟨FitsClay.of_bound (fun i => (g i).1) (.of_forall h), fun i => (g i).2⟩

lemma FitsClay.bound (f : FitsClay m d c) :
    ∃ L k, ∀ᶠ i in m.U, Bound (m.step i) (d i) L k (c i) := by
  obtain ⟨A,hA⟩ := (m.step_eps _).mpr f.std.rad
  obtain ⟨N,hN⟩ := f.std.sites
  obtain ⟨B,hB⟩ := f.size
  obtain ⟨k,hk⟩ := f.number
  let L := max (max A N) (max B 1)
  refine ⟨L,k,?_⟩
  filter_upwards [hA,hN,hB,hk] with i ha hn hb hk
  refine ⟨(div_le_iff₀ (m.step_pos i)).mp (ha.trans ?_), ?_,
    (div_le_iff₀ (d.pos i)).mp (hb.trans ?_), ?_⟩
  · exact le_max_of_le_left (le_max_left ..)
  · rw [← Clay.stack_sites]
    exact (Nat.cast_le.mpr hn).trans (le_max_of_le_left (le_max_right ..))
  · exact le_max_of_le_right (le_max_left ..)
  · refine ((Nat.cast_le.mpr (le_max_right 1 _)).trans hk).trans ?_
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (m.step_pos i).le) (le_max_right 1 _) k).trans ?_
    exact le_mul_of_one_le_left (by positivity) (le_max_of_le_right (le_max_right ..))

private lemma base_clay (Y : Type) [Fintype Y] :
    ∃ (c : Clay) (_ : c.Var ≃ Y) (a : c.Ink), c.Thin ∧ c.number ≤ 1 ∧
      a.portLayout.sites.card ≤ 2 ∧ a.portLayout.rad ≤ 0 := by
  rcases isEmpty_or_nonempty Y with h|h
  · let c : Clay := {
      I := Empty
      V _ := Empty
      g i := isEmptyElim i }
    let : IsEmpty c.I := inferInstanceAs (IsEmpty Empty)
    exact ⟨c, Equiv.equivOfIsEmpty _ _, Stamp.blank _, fun i => isEmptyElim i,
      by simp [Clay.number,c], atom_sites_card 0 Unit,
      (PortLayout.rad_atom_le 0 Unit).trans_eq abs_zero⟩
  · let g := Gen.wire 0 Y
    exact ⟨Clay.once g, Clay.onceE g, Clay.solo g, fun _ => ⟨h,Tensor.Layout.atom ..,rfl⟩,
      (Clay.once_number _).le, atom_sites_card 0 Y,
      (PortLayout.rad_atom_le 0 Y).trans_eq abs_zero⟩

lemma Clay.rad_le (c : Clay) (a : c.Ink) : c.std.portLayout.rad ≤ a.portLayout.rad :=
  Finset.sup'_mono _ (by rw [std, Stamp.std_sites]; exact a.sites_le) _

private lemma base (i : ι) {L : ℝ} (h : 2 ≤ L) (g : X.dim i ≤ L * d i) (k : ℕ) :
    ∃ q : Tablet (X i), q.Over m.K ∧ q.clay.Thin ∧ Bound (m.step i) (d i) L k q.clay := by
  obtain ⟨c,e,a,t,n,s,r⟩ := base_clay (X i)
  have l : 1 ≤ L := one_le_two.trans h
  refine ⟨(Tablet.frame c).reindex e, (Tablet.frame_over _ (t.over _)).reindex e, t, ?_⟩
  change Bound _ _ _ _ c
  constructor
  · exact ((c.rad_le a).trans r).trans (mul_nonneg (zero_le_one.trans l) (m.step_pos i).le)
  · have f : c.sites.card ≤ 2 := (Finset.card_le_card a.sites_le).trans s
    exact le_trans (by exact_mod_cast f) h
  · rw [Clay.size,Fintype.card_congr e]
    exact g
  · exact le_trans (by exact_mod_cast n) (one_le_mul_of_one_le_of_one_le l
      (one_le_pow₀ (le_max_left ..)))

lemma Tray.fund (t : Tray m d X p) (h : Covers d X) :
    ∃ q, Tray m d X q ∧ Funded m d X q ∧
      (∀ᶠ i in m.U, p i = q i) ∧ (∀ i, p i = q i ∨ (q i).clay.Thin) := by
  classical
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,k,h⟩ := t.clay.bound
  let L := max M (max N 2)
  let P i (q : Tablet (X i)) := Bound (m.step i) (d i) L k q.clay
  have ex (i) : ∃ q, P i q ∧ q.Over m.K ∧ (P i (p i) → p i = q) ∧ (p i = q ∨ q.clay.Thin) := by
    by_cases e : P i (p i)
    · exact ⟨_,e,t.over i,fun _ => rfl, .inl rfl⟩
    have g : X.dim i ≤ L * d i := (hN i).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) (d.pos i).le)
    obtain ⟨q,f,r,b⟩ := base (m := m) i (le_max_of_le_right (le_max_right ..)) g k
    exact ⟨_,b,f,(e · |>.elim), .inr r⟩
  choose q a b e l using ex
  have f : Funded m d X q := ⟨L,k,a⟩
  exact ⟨_,f.tray b,f, h.mono (fun i hi =>
    e i (hi.mono (m.step_pos i) (d.pos i) (le_max_left ..) le_rfl)),l⟩

private lemma cast_pos {Y : Type} [Fintype Y] (p : PP Y) {K}
    (k : InMat K p.gen.mat) :
    ∃ (q : Tablet Y) (s : q.clay.Ink), q.clay.Positive ∧ q.pack s = p ∧ q.Over K ∧
      max 1 q.clay.number ≤ 1 ∧ q.clay.size ≤ p.size := by
  rcases isEmpty_or_nonempty (p.K ⊕ Y) with h|h
  · obtain ⟨q,s,t,e,f,r,u⟩ := Cut.tablet p (Cut.void p.gen) k
    exact ⟨q,s,t.positive,e,f,r,u.trans p.size_nonneg⟩
  · exact ⟨Tablet.castSingle p, Clay.solo p.gen, fun _ => h, Tablet.castSingle_pack p,
      Tablet.castSingle_over p k, by simp [Tablet.castSingle,Clay.once_number],
      (Clay.once_size _).le⟩

theorem expand_positive (p : Scroll m d X) :
    ∃ (q : ∀ i, Tablet (X i)) (t : Tray m d X q)
      (s : ∀ i, (q i).clay.Ink) (h : FitsInk m _ s),
      (∀ i, (q i).clay.Positive) ∧ t.pack h = p := by
  choose q s pos a f r u using (fun i => cast_pos _ (p.field i))
  have h := FitsInk.of_pack p a
  exact ⟨q, ⟨⟨h.std,p.size.of_le (fun i =>
    div_le_div_of_nonneg_right (u i) (d.pos i).le),
    m.polyn_one.of_le r, fun i => (f i).1⟩, fun i => (f i).2⟩, s,h,pos,Scroll.ext a⟩

variable [Hot] {C : PriceSystem ι}

theorem strict_funded (h : Covers d X) (x : AmbientLattice C d X) :
    x.Strict ↔ ∃ p, ∃ t : Tray C.mood d X p,
      Funded C.mood d X p ∧ (∀ i, (p i).clay.Positive) ∧ t.lat C = x := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨r,u,s,a,pos,rfl⟩ := expand_positive p
    obtain ⟨q,t,f,e,g⟩ := u.fund h
    refine ⟨q,t,f,fun i => ?_, ((u.lat_pack C a).trans (u.lat_congr C t e)).symm⟩
    rcases g i with z|b
    · rw [← z]; exact pos i
    · exact b.positive
  · rintro ⟨p,t,-,-,rfl⟩; exact t.strict C

theorem good_funded (h : Covers d X) (x : AmbientLattice C d X) :
    x.Good ↔ ∃ p, ∃ t : Tray C.mood d X p,
      Funded C.mood d X p ∧ (∀ i, (p i).clay.Thin) ∧ t.lat C = x := by
  rw [good_iff]
  constructor
  · rintro ⟨p,u,a,rfl⟩
    obtain ⟨q,t,f,e,g⟩ := u.fund h
    refine ⟨q,t,f,fun i => ?_, (u.lat_congr C t e).symm⟩
    rcases g i with z|b
    · rw [← z]; exact a i
    · exact b
  · rintro ⟨p,t,-,b⟩; exact ⟨p,t,b⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
