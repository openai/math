module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Marker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI

/-!
# Turning the dial from generic coefficients to specialized sounds

Paper 4 despecialization:Transfer. The remaining geometric input for the
three-way heat argument. A binomial presentation in width k gives the
full-motion lens once the specialization is fresh and the constant
coefficient generically invertible; a record of its matrix coefficients
controls specialization costs (`Booth.trial`).

`Toll.sum`, `Charge.sum`: the two costs we track on a generic
endomorphism. For short words, have sounds (endomorphisms matching a
torsion action on the nose after evaluation) expressible as a sum with
radix coefficients, the *endocat* coefficients controlled in both costs.
See `Page` to read a sheet and its letters as a dial and these coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith}

namespace Dial

variable (r : R.Radix) {k : ℝ} (hk : 0 ≤ k)

abbrev a (r : R.Radix) (k : ℝ) : Mark r.v k := r.a k
abbrev b (r : R.Radix) (k : ℝ) : Mark r.v k := r.b k

include hk
theorem a_gen : (a r k).gen = aid _ := r.map_a hk
theorem b_gen : (b r k).gen = r.χ k := r.map_b hk

theorem epic : (bip.desc (a r k) (b r k)).Epic := by
  apply Mor.epic_iff_range.mpr
  rw [bip.range_desc]
  unfold a b Radix.a Radix.b
  rw [r.v.lineUnit.inv_epic.range_seq, r.v.lineUnit.inv_epic.range_seq, ← bip.range_desc]
  exact (r.epic_step hk).range

/-- The two-marker syzygy receives the negative line with torsion
cokernel, so has slopes ≥ -k. -/
theorem syzygy [Compatible R] :
    SlopeGE (-k) (bip.desc (a r k) (b r k)).ker.obj := by
  have hk' : -k ≤ 0 := neg_nonpos.mpr hk
  let z := bip.desc (a r k) (b r k)
  let d := bip.lift (-(r.step (-k) 0 ≫ₐ r.v.lineUnit.hom))
    (r.v.step (-k) 0 ≫ₐ r.v.lineUnit.hom)
  have hd : d.range ≤ z.ker := by
    rw [Mor.range_le_ker_iff, bip.lift_desc, Mor.neg_seq, neg_add_eq_zero]
    unfold a b Radix.a Radix.b
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv_seq, IsoA.hom_inv_seq]
    apply (r.v.lineBundle _).map_injective (r.v.lineBundle _)
    rw [Bundle.map_seq _ (r.v.lineBundle 0), Bundle.map_seq _ (r.v.lineBundle 0),
      r.map_step hk', r.v.map_step hk', r.map_step hk, r.v.map_step hk, sub_zero,
      zero_sub, neg_neg, Mor.seq_aid, Mor.aid_seq]
  let i := z.ker.lift d hd
  have hi : i.Monic := by
    apply Mor.Monic.of_seq (g := z.ker.incl)
    rw [Sb.lift_incl]
    apply Mor.Monic.of_seq (g := bip.snd)
    rw [bip.lift_snd]
    refine Mor.Monic.seq ?_ r.v.lineUnit.hom_monic
    apply (Shell.mono_iff (Shell.line r.v (-k)) (Shell.line r.v 0) _).mp
    exact Eq.mpr (congrArg Mor.Monic (r.v.map_step hk')) (IsoA.refl _).hom_monic
  have hs : ShortExactA i i.range.proj := ⟨hi,i.exact_range,i.range.proj_epic⟩
  apply SlopeGE.extension hs
  · have h : SlopeGE 0 (tUnit R.C) := R.unit.slopeGE_of_neutral NeutralTensor.unit
    exact ((Mark.stride (a r (-k)) r.weight).ge.mpr h).iso (tRUnit _)
  · have h := R.rk_exact hs
    have h' := R.rk_exact ⟨z.ker.incl_monic,z.exact_ker,epic r hk⟩
    rw [R.rk_bip,R.rk_unit,h,Shell.rk_line,Shell.rk_line] at h'
    have : IsTorsion i.range.quot := R.rk_eq_zero.mp (by linarith)
    exact slopeGE_torsion ..

end Dial

/-- One-width specialized binomial. No neutral assumption on W here. -/
structure Dial (r : R.Radix) (k : ℕ) {X : R.G}
    (W : Shell X) (g : IsoA X X) (T : R.C) where
  S : Mor W.obj W.obj
  map : W.map W S = g.hom
  q : Mor (r.l k ⊗ₒ W.obj) T
  seq : ShortExactA (r.bin k S) q
  fresh : (Map.id R).IsFresh T

namespace Dial

variable {r : R.Radix} {k : ℕ} {X : R.G} {W : Shell X} {g : IsoA X X} {T : R.C}
    (d : Dial r k W g T)

/-- Evaluation on the naked lattice. -/
def warm : Mor W.obj T := r.rise k W.obj ≫ₐ d.q

/-- Certificate to transport the action of f at torsion. -/
def Sounds (f : Mor X X) (z : Mor T T) : Prop :=
  ∃ u, W.map (W.twist r.v k) u = f ∧ u ≫ₐ d.q = d.warm ≫ₐ z

variable [Compatible R] (t : R.SlopeTilt)
  {O : Orbit r.v W.form T}

omit [Compatible R] in
private theorem marked {x : ℝ} (m : Mark r.v x)
    (fresh : (Map.id R).IsFresh T) (h : m.gen.Monic) : (m.j T).IsIso :=
  Mark.iso h (R.rk_eq_zero.mpr fresh.toIsTorsion)
    (fun U _ => (fresh.zero_tensor U).of_iso (tBraid ..))

include d t

theorem safe : Safe r.v T :=
  Lifting.safe t r.weight fun x hx => ⟨_, a_gen r hx,
    marked _ d.fresh (by rw [a_gen r hx]; exact (IsoA.refl _).hom_monic)⟩

/-- Dial produces a lens that hears every sound. -/
theorem lens :
    ∃ (O : Orbit r.v W.form T) (e : IsoA T T)
      (rot : Rotor t ((a r k).stride r.weight) T),
      Lens O g e rot ∧ ∀ f z, d.Sounds f z → O.Acts f z := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha := a_gen r hk
  have ia := marked (a r k) d.fresh (by rw [ha]; exact (IsoA.refl _).hom_monic)
  have ib := marked (b r k) d.fresh (by rw [b_gen r hk]; exact (r.isIso _).monic)
  let e := ib.iso.trans ia.iso.symm
  have rot := Mark.rotor _ t r.weight hk ia
  have n : (b r k).j T = e.hom ≫ₐ (a r k).j T := by
    change ib.iso.hom = (_ ≫ₐ ia.iso.inv) ≫ₐ ia.iso.hom
    simp [Mor.seq_assoc]
  have kw := Kin.refl (v := r.v) (L := W.form)
  have kt := kw.twist (A := W) k
  obtain ⟨O,oq⟩ := (d.safe t).orbit kt d.q
  refine ⟨O,e,rot,Mark.lens ha (d.safe t) n
    (Mark.expands n (epic r hk) (syzygy r hk)) ?_,?_⟩
  · refine ⟨W,kw,_, Mark.map_rel ha W d.map, ?_⟩
    rw [oq]; exact d.seq
  · rintro _ _ ⟨u,m,s⟩
    have warm : O.q W = d.warm := by
      rw [warm, ← oq]
      change _ = (a r k).j _ ≫ₐ _
      exact (O.compat kw kt _ (by rw [Mark.map_j, ha, tScalar_aid])).symm
    apply O.acts (d.safe t) kw kt m
    rw [oq,warm]; exact s

end Dial

open Walk

variable {X Y : R.G} {I : Type*}

theorem Toll.sum {v : R.Place} {c : ℝ} (s : Finset I) (u : I → Mor X Y)
    {M : Form X} {L : Form Y} (h : ∀ i ∈ s, Toll v M L (u i) c) :
    Toll v M L (∑ i ∈ s, u i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Form.integral_zero ..
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot]
    exact Form.Integral.add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Charge.sum {F : State (Sb X)} {c : ℤ} (s : Finset I) (u : I → Mor X X)
    (h : ∀ i ∈ s, Charge F (u i) c) :
    Charge F (∑ i ∈ s, u i) c := by
  intro n y hy
  rw [Mor.sum_apply]
  exact Sb.sum_mem _ (fun i hi => h i hi n hy)

theorem Mark.toll {v : R.Place} {k : ℝ} (m : Mark v k) (L : Form X) :
    Toll v L L (tScalar m.gen X) k := by
  have h := (mount L).inj ((mount L).twist v k) (m.j _)
  rwa [m.map_j,Shell.form_twist,Shell.mount_form] at h

namespace Dial

/-- A radix polynomial, with endomorphism coefficients. -/
def poly (r : R.Radix) {k : ℕ} (u : Fin k → Mor X X) :=
  ∑ j, u j ≫ₐ tScalar (r.χ j.val) X

variable {r : R.Radix} {k : ℕ} {u : Fin k → Mor X X}

theorem charge {F : State (Sb X)} {c : ℤ} (h : ∀ j, Charge F (u j) c) :
    Charge F (poly r u) c :=
  Charge.sum _ _ fun j _ n => (h j n).seq (Mark.scalar_sends ..)

theorem toll {M : Form X} {c : ℝ} (h : ∀ j, Toll r.v M M (u j) c) :
    Toll r.v M M (poly r u) (c + k) := by
  apply Toll.sum
  intro j _
  refine (h j).seq ?_
  rw [← b_gen r (Nat.cast_nonneg _)]
  exact (Mark.toll _ _).mono (by exact_mod_cast j.isLt.le)

/-- Canopy requirements on M, L. -/
structure Booth [Compatible R] (r : R.Radix) (W : Shell X)
    (g : IsoA X X) (m p : ℕ) (c : ℤ) where
  M : Form X
  L : Form X
  kin : Kin r.v W.form L
  cage : Caged M
  sandwich : M ≤ L
  diff : Toll r.v L M (aid X) (lag p)
  steady : HullSteady L g
  power : ∀ j ≤ spanN m p + p, Charge cage.flag (g.hom ^ (2^j : ℕ)) c
  surges : Surges m p g.sub (genericRank X) cage.flag
  pos : 0 < R.rank X

namespace Booth

variable [Compatible R] {W : Shell X} {g : IsoA X X}
  {m p : ℕ} {c : ℤ} (b : Booth r W g m p c)

def Clean (f : Mor X X) : Prop :=
  Charge b.cage.flag f c ∧ Toll r.v b.L b.L f c

theorem both {f : Mor X X} (m : Toll r.v b.M b.M f c) (l : Toll r.v b.L b.L f c) :
    b.Clean f :=
  ⟨m.sends r.weight b.cage b.cage,l⟩

variable {T : R.C} (d : Dial r k W g T) {ι : Type}

theorem trial (t : R.SlopeTilt) (hk : (k : ℝ) = boom p)
    [Finite ι] (x : ι → Mor T T)
    (certify : ∀ n ≤ p, ∀ w : Fin n → ι, ∃ u : Fin k → Mor X X,
      d.Sounds (poly r u) (word x w) ∧ ∀ j, b.Clean (u j))
    (hc : 0 ≤ c) {a : ℤ} (ha : c+c ≤ a*p) (pace : Pace a p)
    {T₀ : R.C} {x₀ : ι → Mor T₀ T₀} (amp : Amplifies x₀ x) :
    Trial t x₀ a m p := by
  obtain ⟨O,e,rot,l,s⟩ := d.lens t
  have kin : Kin r.v b.M b.L :=
    ⟨⟨0, Toll.aid_iff.mpr (by rw [Form.shift_zero]; exact b.sandwich)⟩, ⟨_,b.diff⟩⟩
  let h : Relay O g e rot :=
    ⟨l,b.M,b.L,b.kin,b.sandwich,b.steady,b.cage,b.cage.kin r.weight kin⟩
  refine Relay.Lit.trial (h := h) ⟨b.pos,hk,b.diff,b.surges,b.power,?_⟩ hc ha pace amp
  intro n hn w
  obtain ⟨u,q,h⟩ := certify n hn w
  exact ⟨_,s _ _ q, toll (fun j => (h j).2), charge fun j => (h j).1⟩

end Booth

end Dial

namespace Shell

variable (A : Shell X) (B : Shell Y)

@[instance_reducible]
def iso (e : IsoA A.obj B.obj) : IsoA X Y where
  hom := A.map B e.hom
  inv := B.map A e.inv
  hom_inv := by rw [← map_seq,e.hom_inv,map_aid]
  inv_hom := by rw [← map_seq,e.inv_hom,map_aid]

def mapAdd : Mor A.obj B.obj →+ Mor X Y where
  toFun := A.map B
  map_zero' := Bundle.map_zero A.bundle B.bundle
  map_add' := Bundle.map_add A.bundle B.bundle

theorem map_sum (s : Finset I) (f : I → Mor A.obj B.obj) :
    A.map B (∑ i ∈ s, f i) = ∑ i ∈ s, A.map B (f i) :=
  _root_.map_sum (A.mapAdd B) f s

theorem toll (v : R.Place) (c : ℝ) (f : Mor A.obj (B.twist v c).obj) :
    Toll v A.form B.form (A.map (B.twist v c) f) c := by
  have h := A.inj (B.twist v c) f
  rwa [B.form_twist] at h

theorem map_digit (r : R.Radix) {k : ℕ} (j : Fin k) :
    (A.twist r.v 1).map (A.twist r.v k) (r.digit 1 k j.val ▷ₐ A.obj) =
      tScalar (r.χ j.val) X := by
  unfold twist
  rw [map_move_left,map_move_right,map_tensor,A.map_aid]
  have m : (line r.v 1).map (line r.v k) (r.digit 1 k j.val) = r.χ j.val :=
    r.map_digit (Nat.cast_nonneg _) (by rw [add_comm]; exact_mod_cast j.isLt)
  rw [m]
  rfl

@[instance_reducible]
def ofN (V : R.N) : Shell (R.nGen V) := wrap (R.ofN V)

end Shell

namespace Page

variable {r : R.Radix} {k : ℕ} {T : R.C}
    (L : r.Sheet (k : ℝ) T) (fresh : (Map.id R).IsFresh T)

abbrev V := R.nGen L.V
abbrev W := Shell.ofN L.V

def g : IsoA (V L) (V L) := (W L).iso (W L) L.iso.iso

@[instance_reducible]
def dial (fresh : (Map.id R).IsFresh T) : Dial r k (W L) (g L) T :=
  ⟨L.S,rfl,L.q,L.seq,fresh⟩

variable {L} {x : Mor T T} (a : Radix.Letter L x) (j : Fin k)

/-- The generic coefficients. -/
def coeff := (W L).map ((W L).twist r.v 1) (a.part j)

theorem toll : Toll r.v (W L).form (W L).form (coeff a j) 1 :=
  (W L).toll ..

theorem comm : (g L).hom ≫ₐ coeff a j = coeff a j ≫ₐ (g L).hom := by
  let W := Page.W L
  change W.map W L.S ≫ₐ _ = _ ≫ₐ W.map W L.S
  unfold coeff
  rw [← Shell.map_seq, a.comm]
  erw [Shell.map_seq _ (W.twist r.v 1), W.map_twist]

theorem sounds : (dial L fresh).Sounds (Dial.poly r (coeff a)) x := by
  refine ⟨_,?_,a.recovers.symm.trans (Mor.seq_assoc _ _ x).symm⟩
  rw [Shell.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [Shell.map_seq _ ((W L).twist r.v 1), Shell.map_digit]
  rfl

end Page

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
