module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Cloth
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Nozzle
public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.RowsAPI

/-!
# Completing the recipe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall MeasureTheory Lintel

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
    {I : Type} {b : I → Badge S (baseAlg R.k)}

lemma Fire.there [TouchAPI R.k] {d} (hx : X.Fertile d) (u : Fire X) {p}
    (hp : p ∈ u.stroke.zeros) :
    ∃ a : X.param.Touch, a.center = p ∧ 0 < u.atTouch a := by
  obtain ⟨a, rfl⟩ := Parameter.touch_at hx.chart hx.good.dense
    (hx.range ▸ u.vertical hx hp)
  exact ⟨a, rfl, (u.through hx.good.toRegular a).mp hp⟩

variable {u : Fire X} {t : Ticket X} {n : ℕ}
  (e : ∀ a, n * Parameter.Touch.eval a t.D = u.atTouch a)

include e in
lemma Ticket.cut (a) (ha : 0 < u.atTouch a) : 0 < a.eval t.D :=
  pos_of_mul_pos_right ((e a).symm ▸ ha) (Nat.cast_nonneg n)

variable {f : X.space ⟶ O.space} {m : ℤ} (hf : LiesOver X f m)

lemma over_pt (h : LiesOver X f m) (p) :
    ptMap X.special.base p =
      ptMap (f ≫ O.base) (ptMap X.spIncl p) := by
  rw [← ptMap_comp, h.special.w_assoc]
  rfl

include hf e in
lemma Ticket.planted [TouchAPI R.k] {d} (hx : X.Fertile d)
    (h : t.Fits f b) (ho : Orchard b O.level) :
    Planted X u.stroke b := by
  refine ⟨u.vertical hx, ho, fun p hp => ?_⟩
  obtain ⟨a, ea, ha⟩ := u.there hx hp
  rw [Set.mem_preimage, over_pt hf, ← ea, Set.mem_iUnion]
  exact h.covers a (cut e _ ha)

variable {D : Setting R} {r : Reading D O}

lemma maple (b : Badge S (baseAlg R.k)) (d) :
    ptMap O.base (post r b d) ∈ b.canopy O.level := by
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  apply GD.subset_hull
  rw [Set.mem_singleton_iff, post, ← bpt_comp]
  have e : O.base.app (O.spIncl.app (r.lands b d)) = b.low O.level := r.base b.inspector d
  rw [here, Category.assoc, ofPoint_comp, e]

lemma mono_orchard {l} (h : Orchard b l) (i) :
    Orchard (fun _ : Unit => b i) l :=
  ⟨fun _ _ h => (h rfl).elim, fun _ => h.irred i, fun _ => h.dim i⟩

include hf in
lemma one_refund [Fintype I] {k} (hx : X.Fertile k) {w : I → Fire X}
    (hp : ∀ i, Planted X (w i).stroke (fun _ : Unit => b i))
    (ho : Orchard b O.level) (i d) (a : X.param.Touch)
    (ea : ptMap f a.center = post r (b i) d) :
    (w i).atTouch a = ∑ j, (w j).atTouch a := by
  symm
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ ne => ?_
  apply le_antisymm _ ((w j).nonneg a)
  by_contra! h
  have hpj := ((w j).through hx.good.toRegular a).mpr h
  obtain ⟨p, ep⟩ := (hp j).vertical hpj
  have mem := (hp j).contains (show p ∈ _ by simpa only [Set.mem_preimage, ep] using hpj)
  rw [Set.mem_preimage, over_pt hf, ep, ptMap_comp, ea, Set.mem_iUnion] at mem
  obtain ⟨_, hm⟩ := mem
  exact Set.disjoint_left.mp (ho.apart ne) hm (maple (b i) d)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [ChernAPI R.k] [NeZero O.level] [ChartedAPI R.k] [HarvestAPI S]

lemma Fire.harvest [Fintype I] {f} {W : X.Skiff f} (h : W.Valid)
    {ν μ} (hr : OrchardLaw r ν μ) {A : X.Crop} (ha : A.Minted _ W.current μ)
    (hp : Planted X u.stroke b) (c : ∀ i, Fork O (b i)) (x) :
    ∃ g : I → LocallyConstant D.Stone ℝ,
      u.refund A x * (S.dim + f.dim).factorial =
        ∑ i, ν (g i) / R.Haar.real (b i).stabilizer ∧
      (∀ i d j, j ∈ (b i).stabilizer → g i (MulOpposite.op j • d) = g i d) ∧
      ∀ i d, Draft (c i) W u x (O.spIncl.app (r.lands (b i) d)) (g i d) := by
  rw [u.refund_eq ha x, div_mul_cancel₀]
  · exact HarvestAPI.receipts hr (liesOver h) hp (fun i => (c i).sound)
      (fun i => (c i).oriented) (fun _ _ => by rw [h.fertile.port]; trivial)
      (by rw [List.length_replicate]) rfl W.current
  · exact_mod_cast Nat.factorial_ne_zero _

variable [TouchAPI R.k] [RowsAPI R.k] [HarvestAPI S.duo] [NozzleAPI S.duo]
  [SplitLaw S] [MatchLaw S]

theorem recipe : RecipeLaw S where
  cash := by
    intro I _ O P _ _ f J hj T X W hw X' W' hw'
      D D' r r' ν ν' μ μ' hr hr' A ha A' ha'
      b b' s v belt t t' k c h
    choose forks forks' compat using fun i =>
      MatchLaw.exists_pair O P _ _ (mono_orchard belt.orchard'' i) (belt.match_low i)
    have hx := hw.fertile
    have hx' := hw'.fertile
    obtain ⟨p⟩ := Parameter.rows _ hx.chart hx.normal hx.good.dense
    obtain ⟨p'⟩ := Parameter.rows _ hx'.chart hx'.normal hx'.good.dense
    obtain ⟨n, hn, u, u', e, e', st⟩ := h.cashier hx.good hx'.good p p'
    have hp := Ticket.planted e (liesOver hw) hx h.fits belt.orchard
    have hp' := Ticket.planted e' (liesOver hw') hx' h.fits' belt.orchard'
    obtain ⟨w, pw, ew⟩ := SplitLaw.split hx hp
    obtain ⟨g', eq', inv, draft'⟩ := Fire.harvest hw' hr' ha' hp' forks' t'.net

    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < n by exact_mod_cast hn)).mp
    have fac : (0:ℝ) < (S.dim + S.dim).factorial := by exact_mod_cast Nat.factorial_pos _
    apply (mul_le_mul_iff_left₀ fac).mp
    rw [mul_left_comm, cash_refund e', cash_refunds (fun a => (e a).trans (ew a))]
    rw [dim_duo] at eq'
    refine le_trans ?_ eq'.ge
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_

    obtain ⟨g, eq, -, draft⟩ := Fire.harvest hw hr ha (pw i) (fun _ => forks i) t.net
    rw [Fintype.sum_unique] at eq
    refine le_trans (le_of_eq (congrArg (v * ·) eq)) ?_
    refine belt.pay i (eq.le.trans' ?_) (inv i) (fun d hd => ?_) (fun d d' hd' => ?_)
    · exact mul_nonneg ((w i).refund_nonneg ha.toHonest h.weak) fac.le
    · apply (NozzleAPI.local_bill (liesOver hw') (forks' i).sound.raw (forks' i).oriented
        hp'.vertical (draft' i d)).1
      rintro ⟨y, hy, ey⟩
      obtain ⟨a, rfl, pa⟩ := u'.there hx' hy
      exact hd (h.lit i d a (Ticket.cut e' a pa) ey)
    · have le (a) : (w i).atTouch a ≤ u.atTouch a := by
        rw [ew]
        exact Finset.single_le_sum (fun j _ => (w j).nonneg a) (Finset.mem_univ i)
      obtain ⟨stitch⟩ := st i d d' hd' _ le (fun a ea =>
        (one_refund (liesOver hw) hx pw belt.orchard i d a ea).trans (ew a).symm)
      exact compat i hj hw hw' stitch (draft _ d) (draft' i d')

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
