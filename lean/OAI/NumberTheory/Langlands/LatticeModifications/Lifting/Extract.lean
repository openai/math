module

import OAI.CategoryTheory.Langlands.TensorUnitCoherence

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cable

/-!
# From scenes to a law lift

Proof of `Supply.liftable`. The row cuts reduce to a quotient of high
parts of two equation kernels. The coarse balance for one of them is
immediate by a calculation on tensor kernels. Hence balance for the
other by the row error bound. So both are subjected to the stationary
selection criterion, giving thickness for the row by quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open CategoryTheory.Langlands

open scoped Ac

open Filter Topology Asymptotics ArithmeticIntersections Arith

variable {R : Arith} [Compatible R] {t : R.SlopeTilt}

section Restrict

variable {A X Y : R.C}

/-- A window presenting the pullback is a quotient of the high part
of an equation kernel. The subtrahend uses the full output kernel. -/
theorem section_formula (t : R.SlopeTilt) (y : Mor A Y) (i : Mor X Y) (d : Mor Y Y)
    (hi : i.Monic) (he : ExactA i d) (u : Sb (t.cut X))
    (hu : (t.cut.map i).pull (t.shadow y) = u) :
    let N := (y ≫ₐ d).ker.obj
    t.length.sb u = R.call 0 N - R.call 0 y.ker.obj ∧
    ∃ (a : Mor (R.trunc 0 y.ker.obj).obj (R.trunc 0 N).obj)
      (b : Mor (R.trunc 0 N).obj (t.window u)), ShortExactA a b := by
  let K := (y ≫ₐ d).ker
  have l : (K.incl ≫ₐ y).range ≤ i.range := by
    rw [he.range,Mor.range_le_ker_iff,Mor.seq_assoc,← Mor.range_le_ker_iff,K.range_incl]
  let x := hi.lift _ l
  have e : x ≫ₐ i = K.incl ≫ₐ y := hi.lift_seq _ l
  have h : t.shadow x = u :=
    (t.pull_shadow y x hi K.incl_monic he (y ≫ₐ d).exact_ker e).symm.trans hu
  have m : y.ker ≤ K := y.ker_le_seq d
  have a : ExactA (Sb.ofLE m) x := by
    refine ExactA.iff_range.mpr (K.incl_monic.push_injective ?_)
    rw [← Mor.range_seq,Sb.ofLE_incl,Sb.range_incl,← hi.ker_seq x,e,Mor.ker_seq,
      Mor.push_pull,K.range_incl,inf_eq_left.mpr m]
  obtain ⟨b,_,k⟩ := t.window_short (Sb.ofLE_monic _) a h
  exact ⟨h ▸ t.shadow_size_of (Sb.ofLE_monic _) a,_,b,k⟩

omit [Compatible R] in
theorem split_equation (i : Mor X Y) (h : i.SplitMono) :
    ∃ d : Mor Y Y, i.Monic ∧ ExactA i d := by
  obtain ⟨r,e⟩ := h
  refine ⟨aid Y - (r ≫ₐ i),?_,?_⟩
  · refine Mor.Monic.of_seq (g := r) ?_
    rw [e]; exact (IsoA.refl _).hom_monic
  · intro y
    rw [Mor.sub_apply,Mor.aid_apply, Mor.seq_apply,sub_eq_zero]
    refine ⟨fun k => ⟨_,k.symm⟩, ?_⟩
    rintro ⟨x,rfl⟩
    rw [← Mor.seq_apply i r,e, Mor.aid_apply]

end Restrict

namespace Film
variable {T : ℕ → R.C} {D : Ac.{0}} {F : ℕ → AF D R.C}
    {X Y : D} (f : Film t T)

abbrev repeatAt (F : ℕ → AF D R.C) := fun i : Index => F i.1

/-- Drifting base presentation. -/
def Base (u : Cut (view t (repeatAt F)) X) : Prop :=
  ∃ (M : Index → R.C) (x : ∀ i, Mor (M i) (F i.1 X)) (c : ℝ),
    (∀ i, t.shadow (x i) = u i) ∧
    (∀ p, (f.g p).Drifts (X := F p X) c (fun z => x (p,z))) ∧
    Tendsto (fun i => f.coin.p i * R.call 0 (x i).ker.obj) coarse (𝓝 0)

variable {f}

private theorem ker_value {A B C : R.C} {i : Mor A B} {d : Mor B C}
    (h : i.Monic) (k : ExactA i d) : R.call 0 d.ker.obj = R.call 0 A :=
  R.call_iso _ (d.ker.incl_monic.iso h (by rw [k.range,Sb.range_incl]))

theorem generated (n) (A : R.C) [IsBundle A] (e : ∀ p, IsoA (T p ⊗ₒ A) (F p X)) :
    f.Base (shadow t (F := repeatAt F) (X := X) (fun i =>
      (t.out (f.pin n i) ⊗ₐ aid A) ≫ₐ (e i.1).hom)) := by
  refine ⟨_,_,_,fun _ => rfl, fun p => ((f.g p).drifts n A).post (e p).hom,?_⟩
  have l := f.light n
  unfold Coin.Light at l
  have k := l.mul_const (R.call 0 A)
  rw [zero_mul] at k
  refine squeeze_zero (fun _ => mul_nonneg (f.coin.nonneg _) (R.call_nonneg ..)) ?_ k
  intro i
  rw [mul_assoc,(e _).hom_monic.ker_seq]
  apply mul_le_mul_of_nonneg_left _ (f.coin.nonneg i)
  let U := (t.out (f.pin n i)).ker
  have z := R.exact_right A
  erw [ker_value (z.map_monic U.incl_monic) (z.map_exact (t.out _).exact_ker)]
  have h := R.call_tensor_upper 0 0 U.obj A
  have low : SlopeLT 0 U.obj := t.low _
  rw [add_zero, (R.call_eq_zero_iff ..).mpr low.le,zero_mul,zero_add] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (R.call_nonneg ..)
  rw [R.rk_exact U.short]
  exact le_add_of_nonneg_right (R.rk_nonneg _)

variable {M N : Index → R.C}

theorem add_shadows (x : ∀ i, Mor (M i) (repeatAt F i X))
    (y : ∀ i, Mor (N i) (repeatAt F i Y)) :
    shadow t (fun i => bip.map (x i) (y i) ≫ₐ ((repeatAt F i).bipIso X Y).inv) =
      (shadow t x).plus (shadow t y) := by
  apply le_antisymm
  · rw [← Cut.along_aid,Cut.toPlus,Mor.aid_seq,Mor.aid_seq]
    exact ⟨fun i => Loom.shadow_square t (u := bip.fst) (by simp),
      fun i => Loom.shadow_square t (u := bip.snd) (by simp)⟩
  · rw [← Cut.along_aid,Cut.ofPlus,Mor.seq_aid,Mor.seq_aid]
    exact ⟨fun i => Loom.shadow_square t (u := bip.inl) (by simp),
      fun i => Loom.shadow_square t (u := bip.inr) (by simp)⟩

variable {u : Cut (view t (repeatAt F)) X} {v : Cut (view t (repeatAt F)) Y}

theorem Base.plus (h : f.Base u) (k : f.Base v) : f.Base (u.plus v) := by
  obtain ⟨M,x,c,ex,dx,kx⟩ := h
  obtain ⟨N,y,d,ey,dy,ky⟩ := k
  have lx : shadow t (F := repeatAt F) x = u := Cut.ext ex
  have ly : shadow t (F := repeatAt F) y = v := Cut.ext ey
  rw [← lx,← ly, ← add_shadows]
  refine ⟨_,_,_,fun _ => rfl,
    fun p => ((dx p).bip (dy p)).post ((F p).bipIso X Y).inv,?_⟩
  have z := kx.add ky
  rw [add_zero] at z
  refine z.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [(IsoA.inv_monic _).ker_seq,
    ker_value (bip.monic_map (x i).ker.incl_monic (y i).ker.incl_monic)
      (bip.exact_map (x i).exact_ker (y i).exact_ker), R.call_bip,mul_add]

theorem Base.row (h : f.Base v)
    (hj : ∀ p, ((f.g p).s.j (F p Y)).Monic)
    (a : Mor X Y) (ha : a.SplitMono) (e : v.pull a = u)
    (μ : ℝ) (hm : 0 ≤ μ)
    (bound : (fun i => f.coin.p i * t.length.sb (u i) -
      f.coin.p i * t.length.sb (f.pin 0 i) * μ) =O[coarse] poly) :
    f.coin.Thick f.chosen.f u.ob μ := by
  have sp p : ((F p).map a).SplitMono := by
    obtain ⟨r,l⟩ := ha
    exact ⟨(F p).map r, by rw [← AF.map_seq,l, AF.map_aid]⟩
  choose d md kd using fun p => split_equation _ (sp p)
  obtain ⟨M,x,c,ex,dx,kx⟩ := h
  have z i := section_formula t (x i) _ _ (md i.1) (kd i.1) (u i)
    (by rw [ex,← e]; rfl)
  let N (i : Index) := (x i ≫ₐ d i.1).ker.obj
  have k := bounded kx
  have b₀ : f.Balanced 0 (fun i => (x i).ker.obj) := by
    simp only [Balanced,mul_zero,sub_zero]
    exact k
  have b : f.Balanced μ N := by
    refine (k.add bound).congr_left fun i => ?_
    rw [(z i).1]
    dsimp only [N]; ring
  choose j q sq using fun i => (z i).2
  have l := b₀.thick le_rfl (fun p => (dx p).slides (hj p))
  have r := b.thick hm (fun p => ((dx p).post (d p)).slides (hj p))
  rw [← sub_zero μ]
  exact Coin.Thick.quotient sq l r

end Film

open Film

/-- Wiring a film. -/
structure Reel {D : Ac.{0}} (t : R.SlopeTilt) (S : ActionA D R.RatCat) (T : D) where
  F : ℕ → AF D R.C
  loom : ∀ p, Loom (F p) S
  f : Film t (fun p => F p T)

namespace Reel

variable {D : Ac.{0}} {S : ActionA D R.RatCat} {T : D}
    (r : Reel t S T)

def cable : Cable t S T (repeatAt r.F) where
  looms := ⟨fun i => r.loom i.1⟩
  pin n := ⟨r.f.pin n⟩
  coin := r.f.coin
  base := coarse
  light := r.f.light

theorem inside (n) (i : Index) :
    r.f.pin n i ≤ r.f.pin 0 i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ((r.f.g _).step _ _).trans ih

theorem tame : r.cable.Tame poly where
  inside n i := r.inside n i
  const := bounded tendsto_const_nhds
  spend n := by
    apply bigO r.f.C
    filter_upwards [first.eventually r.f.good] with i hi
    change |r.f.coin.p i * t.length.sb (r.f.pin n i) -
      r.f.coin.p i * t.length.sb (r.f.pin 0 i)| ≤ _
    rw [abs_sub_comm, ← mul_sub,
      abs_of_nonneg (mul_nonneg (r.f.coin.nonneg _)
        (sub_nonneg.mpr (t.length.sb_mono (r.inside n i))))]
    dsimp only [Film.coin]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi.spend n i.2) r.f.pos.le

abbrev eva (p) := r.cable.toWire.seq (r.F p)
abbrev tag (X : r.cable.W) := Wire.label (r.cable.raw X)

theorem input_base (n) (X : r.cable.W) :
    Base (F := r.eva) r.f (r.cable.input n X) :=
  generated (F := r.eva) n (r.tag X).a.obj (fun p => (r.tag X).aim (r.loom p))

theorem base {X : r.cable.W} (u : Cut (view t r.cable.eva) X)
    (h : r.cable.palette.Base u) : Base (F := r.eva) r.f u := by
  induction h with
  | gen h =>
    obtain ⟨_,rfl⟩ := h
    exact r.input_base ..
  | plus _ _ l k => exact Base.plus l k

theorem mono (X : r.cable.W) (p) :
    ((r.f.g p).s.j (r.eva p X)).Monic :=
  (Stride.iso_move (Stride.iso_tensor (r.f.g p).iso _)
    ((r.tag X).aim (r.loom p))).monic

theorem selected : r.cable.Selected r.f.chosen where
  follows := r.f.follows
  high := r.f.high
  pinch n := by
    obtain ⟨u,k,h⟩ := r.f.pinch n
    exact ⟨n+1, fun i => (r.f.g _).step _ _,⟨u⟩,k,h⟩
  rows u h := by
    have k := r.tame.term h.term
    obtain ⟨Y,v,a,b,s,e⟩ := h
    exact (r.base v b).row (r.mono Y) a s e _ ((len _).nonneg _) k

theorem allows (x : Mor T T) (C)
    (h : ∀ᶠ p in atTop, (r.f.g p).Pays C ((r.F p).map x)) :
    r.cable.Allows x := by
  refine ⟨r.f.C * C,?_⟩
  change ∀ᶠ i in coarse, defect (r.f.coin.len t i) (r.f.pin 0 i) (r.f.pin 0 i)
    (t.cut.map ((r.F i.1).map x)) ≤ _
  filter_upwards [first.eventually h] with i hi
  rw [Coin.defect]
  dsimp only [Film.coin]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi i.2) r.f.pos.le

end Reel

variable {D : Ac.{0}} {S : ActionA D R.RatCat} {F : AF D R.C}

omit [Compatible R] in
private theorem tensor_chain {X Y Z : R.C} (f : Mor X Y) (g : Mor Y Z) (A : R.C) :
    (f ≫ₐ g) ⊗ₐ aid A = (f ⊗ₐ aid A) ≫ₐ (g ⊗ₐ aid A) :=
  (tRight A).map_seq f g

def Loom.left (l : Loom F S) (A : R.C) : Loom (F.seq (tLeft A)) S where
  move X a := (tAssoc ..).trans ((tLeft A).iso (l.move X a))
  natural f a b g := by
    simp only [IsoA.trans_hom, AF.seq_map,AF.iso_hom]
    erw [← Mor.seq_assoc,tAssoc_nat,Mor.seq_assoc,Mor.seq_assoc,
      ← (tLeft A).map_seq,← (tLeft A).map_seq,l.natural]
  unit X := by
    erw [IsoA.trans_hom,AF.iso_hom,Mor.seq_assoc,AF.seq_map, ← AF.map_seq,l.unit]
    exact tAssoc_tRUnit ..
  assoc X a b := by
    simp only [IsoA.trans_hom,AF.iso_hom,AF.seq_map,Mor.seq_assoc]
    erw [tensor_chain,Mor.seq_assoc]
    erw [← Mor.seq_assoc (((tLeft A).map _) ⊗ₐ aid _), tAssoc_nat,Mor.seq_assoc,
      ← (tLeft A).map_seq, ← (tLeft A).map_seq,l.assoc,(tLeft A).map_seq]
    erw [← Mor.seq_assoc (tAssoc A _ _ |>.hom),
      ← Mor.seq_assoc, tPentagon, Mor.seq_assoc]
    rfl

private theorem totalize {A : Type} {P : ℕ → A → Prop} (h : ∀ᶠ p in atTop, ∃ a, P p a) :
    ∃ a : ℕ → A, ∀ᶠ p in atTop, P p (a p) := by
  obtain ⟨n,k⟩ := eventually_atTop.mp h
  refine ⟨fun p => (k (max p n) (le_max_right ..)).choose, ?_⟩
  filter_upwards [eventually_ge_atTop n] with p hp
  refine (congrArg (fun q => P q _) (max_eq_left hp)).mp ?_
  exact (k _ (le_max_right p n)).choose_spec

open Law

/-- Supply on a tuple evaluated by a loom gives a compatible law lift. -/
theorem Supply.liftable
    [AllLengths R.RatCat] [Serre.Available.{0}] [Calc] [EnvelopeAPI] [Double.AmplificationAPI]
    {T : D} {ι : Type} (x : ι → Mor T T)
    (h : Supply t (fun i => F.map (x i)))
    (select : Walk.Select)
    (l : Loom F S)
    (hon : Wire.Honest S T)
    (hb : Batteries (beige (R := R))) (hs : S.Coherent)
    (j : JoinPrinciple R.RatCat) :
    Ink.Liftable S.toBiAF x := by
  obtain ⟨m,C,h⟩ := h
  let A := Σ a, Scene t (a ⊗ₒ F T)
  have e : ∀ᶠ p in atTop, ∃ d : A,
      d.2.Good m p ∧ ∀ i, d.2.Pays C ((F.seq (tLeft d.1)).map (x i)) :=
    h.mono fun _ ⟨a,g,k⟩ => ⟨⟨a,g⟩,k⟩
  obtain ⟨d,k⟩ := totalize e
  obtain ⟨f,s⟩ := Film.get select m (fun p => (d p).2) (k.mono fun _ a => a.1)
  let r : Reel t S T := ⟨_, fun p => l.left (d p).1,f⟩
  refine r.selected.liftable hon hb hs j x (fun i => r.allows (x i) C ?_)
  change ∀ᶠ p in atTop, (f.g p).Pays C _
  rw [s]
  exact k.mono fun _ a => a.2 i

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
