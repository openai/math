module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedSubspace
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HullOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ColumnMasks
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanSpecialization

/-!
# Array comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Supply

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
open Batch Pitch.Stock

variable {c : Pitch F} {s r u : c.Stock} {A B X Y : Safe F.C.mood}

section Early
omit [Stabilize.{1,1}]

lemma StageSpool.tensor {x} {y : Hall F.C (A ◇ X)} (h : StageSpool A x y)
    (z : Hall F.C Y) :
    StageSpool A (fun j => x j ⊠ z) (run assocG (y ⊠ z)) := by
  rw [StageSpool, Zone.toCell_run, Zone.toCell_pack,
    show (fun j => (x j ⊠ z).toCell) = _ from funext fun j => Zone.toCell_pack ..]
  exact DigitRing.pack h z.toCell

lemma StageSpool.tail {x} {y : Hall F.C (A ◇ X)} (h : StageSpool A x y)
    (g : X ⇝ Y) :
    StageSpool A (fun j => run g (x j)) (run (idG ⨷ g) y) := by
  rw [StageSpool, Zone.toCell_run,
    show (fun j => (run g (x j)).toCell) = _ from funext fun j => Zone.toCell_run ..]
  refine DigitRing.pushes h (fun i _ => g.mat i)
    (fun j => Cell.pushes_run (W := F.W) g.toDoor (x j).toCell) ?_
  refine (Cell.pushes_run ..).congr fun i => ?_
  exact (OAI.Analysis.MatrixNorm.rowBlockDiagonal_const _).symm

end Early

variable {x x' : Index A.toReg → s.P X} {y y' : s.P (A ◇ X)}

lemma Strict.large (h : Strict A x y) :
    ∃ t : s.Tray, ∀ v, t ≤ v →
      ∃ f g, StageSpool A f g ∧ x = (fun j => s.place v (f j)) ∧ y = s.bends v g := by
  obtain ⟨t,f,g,k,rfl,rfl⟩ := h
  refine ⟨t, fun v e => ⟨fun j => thru e (f j), thruB e g, ?_,
    funext fun j => (place_thru ..).symm, (bends_thru ..).symm⟩⟩
  exact (k.tensor _).tail _

lemma Strict.both (h : Strict A x y) (k : Strict A x' y') :
    ∃ v f g f' g', StageSpool A f g ∧ StageSpool A f' g' ∧
      x = (fun j => s.place v (f j)) ∧ y = s.bends v g ∧
      x' = (fun j => s.place v (f' j)) ∧ y' = s.bends v g' := by
  obtain ⟨t,a⟩ := h.large
  obtain ⟨t',b⟩ := k.large
  obtain ⟨v,e,e'⟩ := exists_ge_ge t t'
  obtain ⟨f,g,hf,rfl,rfl⟩ := a v e
  obtain ⟨f',g',hf',rfl,rfl⟩ := b v e'
  exact ⟨_,_,_,_,_,hf,hf',rfl,rfl,rfl,rfl⟩

namespace Pitch.Stock

lemma bills_place (t : s.Tray) : Bills (s.place (X := X) t) :=
  Whole.bills_place ..

lemma iso_place (t : s.Tray) : Isometry (s.place (X := X) t) :=
  Whole.iso_place _ _ _

end Pitch.Stock

lemma packed (s : c.Stock) (A X : Safe F.C.mood) (hA : Cheap F.W.toPace A) :
    Packed F.b.U (Strict (s := s) (X := X) A) where
  volume h := by
    obtain ⟨v,f,g,hf,rfl,rfl⟩ := h
    simp only [(bills_place v).price_zero, (bills_bends v).price_zero]
    exact (DigitRing.table hf).volume hA
  calls h k t := by
    obtain ⟨v,f,g,f',g',hf,hf',rfl,rfl,rfl,rfl⟩ := h.both k
    simp only [(bills_place v).call_eq, (bills_bends v).call_eq]
    exact (DigitRing.table hf).calls (DigitRing.table hf') hA t
  metric h k := by
    intro r hr
    have h₀ := dist_nonneg.trans (hr (fun _ => Classical.ofNonempty))
    obtain ⟨v,f,g,f',g',hf,hf',rfl,rfl,rfl,rfl⟩ := h.both k
    simp only [(iso_place v).dist_eq] at hr
    rw [(iso_bends v).dist_eq, ← Zone.dist_toCell]
    exact le_of_sq_le_sq ((DigitRing.table hf).dist_sq_le (DigitRing.table hf') hA
      (.const _) (fun j => by
        rw [Zone.dist_toCell]; exact pow_le_pow_left₀ dist_nonneg (hr j) 2)) h₀

lemma Strict.sup (h : Strict A x y) (k : Strict A x' y') :
    Strict A (fun j => x j ⊔ x' j) (y ⊔ y') := by
  obtain ⟨v,f,g,f',g',hf,hf',rfl,rfl,rfl,rfl⟩ := h.both k
  refine ⟨v,fun j => f j ⊔ f' j,g ⊔ g',?_,
    funext fun j => ((bills_place _).lift_sup ..).symm, ((bills_bends _).lift_sup ..).symm⟩
  rw [StageSpool, Zone.toCell_sup,
    show (fun j => (f j ⊔ f' j).toCell) = _ from funext fun j => Zone.toCell_sup ..]
  exact DigitRing.sup hf hf'

lemma ArrayOf.sup (h : ArrayOf A x y) (k : ArrayOf A x' y') :
    ArrayOf A (fun j => x j ⊔ x' j) (y ⊔ y') := by
  intro ε hε
  obtain ⟨_,_,f,a,b⟩ := h _ (half_pos hε)
  obtain ⟨_,_,g,c,d⟩ := k _ (half_pos hε)
  exact ⟨_,_,f.sup g, fun j => (dist_sup_le ..).trans ((add_le_add (a j) (c j)).trans
      (add_halves ε).le),
    (dist_sup_le ..).trans ((add_le_add b d).trans (add_halves ε).le)⟩

lemma Strict.inf (h : Strict A x y) (k : Strict A x' y') :
    Strict A (fun j => x j ⊓ x' j) (y ⊓ y') := by
  obtain ⟨v,f,g,f',g',hf,hf',rfl,rfl,rfl,rfl⟩ := h.both k
  refine ⟨v,fun j => f j ⊓ f' j,g ⊓ g',?_,
    funext fun j => ((bills_place _).lift_inf ..).symm, ((bills_bends _).lift_inf ..).symm⟩
  rw [StageSpool, Zone.toCell_inf,
    show (fun j => (f j ⊓ f' j).toCell) = _ from funext fun j => Zone.toCell_inf ..]
  exact DigitRing.inf hf hf'

lemma ArrayOf.inf (h : ArrayOf A x y) (k : ArrayOf A x' y') :
    ArrayOf A (fun j => x j ⊓ x' j) (y ⊓ y') := by
  intro ε hε
  obtain ⟨_,_,f,a,b⟩ := h _ (half_pos hε)
  obtain ⟨_,_,g,c,d⟩ := k _ (half_pos hε)
  exact ⟨_,_,f.inf g, fun j => (dist_inf_le ..).trans ((add_le_add (a j) (c j)).trans
      (add_halves ε).le),
    (dist_inf_le ..).trans ((add_le_add b d).trans (add_halves ε).le)⟩

lemma Strict.shift (h : Strict A x y) (w : ℝ) :
    Strict A (fun j => shift (x j) w) (shift y w) := by
  obtain ⟨v,f,g,hf,rfl,rfl⟩ := h
  refine ⟨v,fun j => ShiftedLattice.shift (f j) w,ShiftedLattice.shift g w,?_,
    funext fun j => ((bills_place _).lift_shift ..).symm, ((bills_bends _).lift_shift ..).symm⟩
  rw [StageSpool, Zone.toCell_shift,
    show (fun j => (ShiftedLattice.shift (f j) w).toCell) = _ from funext fun j => Zone.toCell_shift ..]
  exact DigitRing.shift hf w

lemma ArrayOf.shift (h : ArrayOf A x y) (w : ℝ) :
    ArrayOf A (fun j => shift (x j) w) (shift y w) := by
  intro ε hε
  obtain ⟨_,_,f,a,b⟩ := h _ hε
  exact ⟨_,_,f.shift w, fun j => (dist_shift ..).trans_le (a j), (dist_shift ..).trans_le b⟩

lemma StageSpool.solo {x} {y : Hall F.C (A ◇ X)} (h : StageSpool A x y) :
    Strict A (fun j => s.solo (x j)) (s.solo y) :=
  ⟨.nil, _, _, h.tensor (hallO F.C _), funext fun _ => (Whole.place_pack_o ..).symm,
    (bends_o ..).symm⟩

lemma Strict.tensor (k : Strict A x y) (h : Couple s r u)
    (v : r.Tray) (z : Hall F.C (Y ◇ v.reg)) :
    Strict A (fun j => h.tensor (x j) (r.place v z)) (h.attach y (r.place v z)) := by
  obtain ⟨t,f,g,hf,rfl,rfl⟩ := k
  exact ⟨h.tray t v,_,_, (hf.tensor z).tail weaveG,
    funext fun _ => h.tensor_place t v _ z, h.attach_bends t v g z⟩

lemma ArrayOf.tensor (k : ArrayOf A x y) (h : Couple s r u) (z : r.P Y) :
    ArrayOf A (fun j => h.tensor (x j) z) (h.attach y z) := by
  intro ε hε
  obtain ⟨x',y',f,a,b⟩ := k _ (half_pos hε)
  obtain ⟨v,z',d⟩ := (Whole.port F.C c.l r.I Y).approx z (half_pos hε)
  change dist z (r.place v z') < _ at d
  refine ⟨_,_,f.tensor h v z', fun j => ?_, ?_⟩
  · apply (dist_triangle _ (h.tensor (x' j) z) _).trans
    unfold Couple.tensor
    rw [((table ..).iso_tensor_right _ _).dist_eq, ((table ..).iso_tensor_left _ _).dist_eq]
    exact (add_le_add (a j) d.le).trans (add_halves ε).le
  · apply (dist_triangle _ (h.attach y' z) _).trans
    rw [(h.iso_attach_right z).dist_eq, (h.iso_attach_left _).dist_eq]
    exact (add_le_add b d.le).trans (add_halves ε).le

lemma ArrayOf.copies (A : Safe F.C.mood) (x : s.P X) :
    ArrayOf A (fun _ => x) (s.copies A x) := by
  intro ε hε
  obtain ⟨t,z,d⟩ := (Whole.port F.C c.l s.I X).approx x hε
  change dist x (s.place t z) < _ at d
  refine ⟨fun _ => s.place t z, s.copies A (s.place t z),
    ⟨t,_,_,?_, rfl,copies_place A t z⟩, fun _ => d.le, ((s.iso_copies _).dist_eq ..).trans_le d.le⟩
  rw [StageSpool, Zone.toCell_pack, Zone.toCell_hallO]
  exact spool_const ..

lemma arrayLaws (s : c.Stock) (A X : Safe F.C.mood) (h : Cheap F.W.toPace A) :
    ArrayLaws s A X where
  solo g := Hull.of g.solo
  unique := (packed s A X h).unique
  le := (packed s A X h).le
  dist_le x y e := (packed s A X h).dist_le x y e
  sup := ArrayOf.sup
  inf := ArrayOf.inf
  shift r x := x.shift r
  copies := ArrayOf.copies A
  copies_solo := copies_solo A
  copies_place := copies_place A
  copies_iso := iso_copies A
  support_copies _ := span_copies A
  tensor k _ _ _ z g := g.tensor k z
  tensor_copies k _ x y := k.copies_tensor A x y

open Filter Topology

omit [Stabilize.{1,1}] in
private lemma stage_select (A : Safe F.C.mood) {n : ℕ} (f : Fin n → Hall F.C X)
    {L : ℝ} (k : ∀ p q, shift (f p) (-L) ≤ f q)
    (tag : ∀ i, A i → Fin n) :
    ∃ y, StageSpool A (pick F.b.U A tag f) y := by
  have sl p q : shift (f p).toCell (-L) ≤ (f q).toCell := by
    rw [← Zone.toCell_shift, Zone.toCell_le]
    exact k p q
  obtain ⟨y,h,z,rfl⟩ := select (J := A) (fun j => (f j).toCell) sl tag
    (Set.range (fun z : Hall F.C (A ◇ X) => z.toCell))
    (by
      rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
      exact ⟨z ⊔ w,Zone.toCell_sup ..⟩)
    (by
      intro p M y _ _ h
      have : Pushes (hallO _ A ⊠ f p).toCell y M := by
        rw [Zone.toCell_pack, Zone.toCell_hallO]
        exact h
      exact Zone.mem_range_toCell.mpr (Room.Cured.of_pushes (hallO _ A ⊠ f p).cured this))
  exact ⟨z,h⟩

private lemma equip {T : Set s.Tray} (hne : T.Nonempty) (hd : DirectedOn (· ≤ ·) T)
    {J : Type*} [Finite J] (x : J → s.P X) (hx : ∀ j, x j ∈ span T X) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ T, ∃ (y : J → Hall F.C (X ◇ t.reg)) (L : ℝ),
      (∀ p q, shift (y p) (-L) ≤ y q) ∧ (∀ j, dist (x j) (s.place t (y j)) < ε) := by
  have ha j : ∃ t : T, ∃ z, dist (x j) (s.place t z) < ε := by
    obtain ⟨_,⟨t,ht,z,rfl⟩,d⟩ := Metric.mem_closure_iff.mp (hx j) ε he
    exact ⟨⟨t,ht⟩,z,d⟩
  choose v z hv using ha
  have := hne.to_subtype
  have : IsDirectedOrder T := ⟨hd.directed_val⟩
  obtain ⟨t,ht⟩ := Finite.exists_le v
  let y j := thru (show (v j).val ≤ t.val from ht j) (z j)
  have good j : ∀ᶠ L in (atTop : Filter ℝ),
      dist (x j) (s.place t (clip (y j) (hallO _ _) L)) < ε :=
    ((tendsto_const_nhds (x := x j)).dist (((iso_place t.val).continuous.tendsto _).comp
      (tendsto_clip (y j) (hallO _ _)))).eventually
        (gt_mem_nhds (by unfold y; rw [place_thru]; exact hv j))
  obtain ⟨L,h,hL⟩ := ((eventually_all.mpr good).and (eventually_ge_atTop 0)).exists
  exact ⟨_,t.property,(fun j => clip (y j) (hallO _ _) L),L+L,
    fun p q => ((clip_strip (y p) (hallO _ _) hL).trans (clip_strip (y q) _ hL).symm).symm.lower,h⟩

section
variable {K : Type*} [MetricSpace K] [CompactSpace K] (z : ∀ i, A i → K)
variable {f : K → s.P X}

-- net argument of HullOps.Packed.pick_exists, retaining support
private lemma approximation (hf : Continuous f)
    {T : Set s.Tray} (hne : T.Nonempty) (hd : DirectedOn (· ≤ ·) T)
    (hs : ∀ x, f x ∈ span T X) {ε : ℝ} (he : 0 < ε) :
    ∃ x y, Strict A x y ∧ (∀ j, dist (pick F.b.U A z f j) (x j) ≤ ε) ∧
      y ∈ span T (A ◇ X) := by
  obtain ⟨w,sub,fin,hit⟩ := (isCompact_range hf).finite_cover_balls (half_pos he)
  let := fin.fintype
  let e := (Fintype.equivFin w).symm
  have hw (j) : (e j).val ∈ span T X := by
    obtain ⟨x,hx⟩ := sub (e j).property
    rw [← hx]
    exact hs x
  obtain ⟨t,ht,v,L,hL,d⟩ := equip hne hd _ hw (half_pos he)
  have find i j : ∃ p, dist (f (z i j)) (s.place t (v p)) < ε := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hit (Set.mem_range_self (z i j)))
    obtain ⟨hxw,ball⟩ := Set.mem_iUnion.mp hx
    let p := e.symm ⟨x,hxw⟩
    have b : dist (f (z i j)) (e p).val < ε/2 := by
      unfold p; rw [e.apply_symm_apply]; exact ball
    exact ⟨p,(dist_triangle ..).trans_lt ((add_lt_add b (d p)).trans_eq (add_halves ε))⟩
  choose tag d' using find
  obtain ⟨y,hy⟩ := stage_select A v hL tag
  refine ⟨_,_,⟨t,_,y,hy,rfl,rfl⟩, fun j => ?_, span_bends ht y⟩
  have h₁ : Tendsto (fun i => f (z i (j i))) F.b.U (𝓝 (pick F.b.U A z f j)) :=
    (hf.tendsto _).comp (F.b.U.map _).le_nhds_lim
  have h₂ : Tendsto (fun i => s.place t (v (tag i (j i)))) F.b.U
      (𝓝 (s.place t (pick F.b.U A tag v j))) :=
    ((continuous_of_discreteTopology (f := s.place t ∘ v)).tendsto _).comp
      (F.b.U.map _).le_nhds_lim
  exact le_of_tendsto' (h₁.dist h₂) fun i => (d' i (j i)).le

lemma compactArrayLaws (h : Cheap F.W.toPace A) :
    CompactArrayLaws s A X z where
  exists_array f hf := by
    refine (packed s A X h).exists_of_approx (fun _ he => ?_)
    have : Nonempty s.Tray := ⟨.nil⟩
    obtain ⟨_,_,a,b,-⟩ := approximation z hf Set.univ_nonempty directedOn_univ
      (by rw [span_univ]; exact fun _ => trivial) he
    exact ⟨_,_,a,b⟩
  volume hf _ a := (packed s A X h).pick_vol hf a
  metric hf hg _ _ a b := (packed s A X h).pick_dist hf hg a b
  support hf T hne hd hs y g := by
    rw [span, ← closure_closure]
    refine Metric.mem_closure_iff.mpr (fun ε he => ?_)
    obtain ⟨_,_,a,b,d⟩ := approximation z hf hne hd hs (half_pos he)
    exact ⟨_, d, ((packed s A X h).dist_le g (Hull.of a) b).trans_lt (half_lt_self he)⟩

end

omit [OperatorBounds] [Stabilize.{1,1}] in
theorem comparisons : Comparisons :=
  fun s A X h => ⟨arrayLaws s A X h, fun z => compactArrayLaws z h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
