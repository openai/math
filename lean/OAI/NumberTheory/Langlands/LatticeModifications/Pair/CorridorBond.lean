module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Arch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Hall restrictions

A `Bond` connects two pairing halls, e.g., the same chamber run in
a deck and in its enlargement. Each atom in target has *all* its
wire subobjects faithfully transported on viewers via a passive wire
isomorphism and a natural square to a source atom.

Deals can be restricted along a bond independently on each side. This
is useful even if the deals were constructed in intrinsically synchronized
settings (e.g., the era and markers of the two slots constrained to
agree). We can thus use them at intermediate points on an asymmetric walk.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x y z : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]

def Arch.offer {x z : House S} (a : Arch x z)
    {X : S} (u : Offer x.toBase X M) : Offer z.toBase X M where
  tgt := a.send u.tgt
  arrow ω := (a.seed.app X).inv ≫ₐ a.send.map (u.arrow ω)

namespace Arch

variable {a : Arch x.toHouse z.toHouse} {i : x.ix} {k : z.ix}

lemma positive (ha : a.Good) (c : a.Square (x.atom i) (z.atom k))
    {w : x.cat.ac} (hw : (x.atom i).Pos w) :
    (z.atom k).Pos (a.send w) := by
  have e (n)
      (h : IsZeroA (obs (x.atom i).view (x.cat.unpack w) n)) :
      IsZeroA (obs (z.atom k).view (z.cat.unpack (a.send w)) n) := by
    apply IsZeroA.of_iso _ ((z.view k).iso (ha.shift _ n).some.symm)
    apply IsZeroA.of_iso _ (c.app _).symm
    change aid (a.coeff (obs _ (x.cat.unpack w) _)) = 0
    rw [← AF.map_aid, h, AF.map_zero]
  exact ⟨fun n l => e n (hw.1 n l), fun n l => e n (hw.2 n l)⟩

omit [GeneralizedBooleanAlgebra M] in
lemma offer_output (c : a.Square (x.atom i) (z.atom k))
    {X : S} (u : Offer x.toBase X M) (ω : M) :
    (a.chart c X).hom ≫ₐ (z.atom k).output ((a.offer u).arrow ω) =
      a.coeff.map ((x.atom i).output (u.arrow ω)) ≫ₐ (c.app _).hom := by
  change ((a.coeff.map _ ≫ₐ (c.app _).hom ≫ₐ (z.atom k).view.map _) ≫ₐ
    ((z.atom k).run X).inv) ≫ₐ ((z.atom k).run X).hom ≫ₐ
      (z.atom k).view.map (_ ≫ₐ _) = _
  erw [Mor.seq_assoc, IsoA.inv_hom_seq, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq,
    IsoA.hom_inv_seq, Atom.output, AF.map_seq, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (c.natural (u.arrow ω)).symm

lemma offered (ha : a.Good) (cmp : LengthComplete x.coeff)
    {d : Deal x y M} {e : Deal z y M} {Ω j} {u : d.OfferAt j} (hu : d.Offered Ω u)
    (lift : ∀ k : z.ix, ∃ i, ∃ c : a.Square (x.atom i) (z.atom k),
      d.mass i j = e.mass k j ∧ ∀ ω, a.Match c (d.ker i j ω) (e.ker k j ω)) :
    e.Offered (j := j) Ω (a.offer u) where
  pos k := by
    obtain ⟨_,c,_⟩ := lift k
    exact positive ha c (hu.pos _)
  assembly k := by
    obtain ⟨i,c,m,t⟩ := lift k
    rw [← m]
    refine recast_assembly_of (carry_assembly (hu.assembly i) ha.scale)
      (a.chart c _).symm (c.app _) (fun ω => ?_) (fun ω => ?_)
    · rw [t ω, ← Mor.seq_pull]
      change _ = (_ ≫ₐ _).pull _
      rw [IsoA.symm_hom, IsoA.inv_hom, Mor.aid_pull]
    · rw [← offer_output c]
      exact (IsoA.inv_hom_seq ..).symm

end Arch

structure Bond (x z : Hall S) where
  arch : Arch x.toHouse z.toHouse
  pick : z.ix → x.ix
  wire (k) : IsoA (z.wire k) (x.wire (pick k))
  compare (k) : arch.Square (x.atom (pick k)) (z.atom k)

namespace Bond

open CategoryTheory.Langlands

variable (b : Bond x z)

structure Good : Prop where
  arch : b.arch.Good
  cast (k) {B : S} (U : Sb (x.wire (b.pick k) ⊗ₒ B)) :
    b.arch.Match (b.compare k) U (((b.wire k).hom ▷ₐ B).pull U)

def cut (d : Deal x y M) : Deal z y M where
  ker k j ω := ((b.wire k).hom ▷ₐ y.wire j).pull (d.ker (b.pick k) j ω)
  mass k := d.mass (b.pick k)

omit [GeneralizedBooleanAlgebra M] in
lemma flip (d : Deal x y M) (k j ω) :
    (b.cut d).swap.ker j k ω =
      (y.wire j ◁ₐ (b.wire k).hom).pull (d.swap.ker j (b.pick k) ω) := by
  simp only [Deal.swap, cut, ← Mor.seq_pull, tBraid_nat]

variable {b}

omit [GeneralizedBooleanAlgebra M] in
lemma holds [TensorExact S] (hb : b.Good) (d : Deal x y M) (k) :
    b.arch.Holds d (b.cut d) k := by
  refine ⟨_,b.compare k,fun j ω B _ => ?_⟩
  simp only [cut]
  rw [← Arch.pull_amp_left]
  exact hb.cast k _

end Bond

namespace Offer

variable {X Y : S}

def withGuest {x : Base S} (u : Offer x X M) (f : Mor Y X) : Offer x Y M where
  tgt := u.tgt
  arrow ω := x.w.map f ≫ₐ u.arrow ω

omit [GeneralizedBooleanAlgebra M] in
lemma withGuest_output (u : Offer x.toBase X M) (f : Mor Y X) (i : x.ix) (ω) :
    (x.atom i).output ((u.withGuest f).arrow ω) =
      x.real.map (x.wire i ◁ₐ f) ≫ₐ (x.atom i).output (u.arrow ω) := by
  have p : x.real.map (x.wire i ◁ₐ f) ≫ₐ ((x.atom i).run X).hom =
      ((x.atom i).run Y).hom ≫ₐ (x.atom i).view.map (x.w.map f) :=
    (x.atom i).compare.natural f
  simp only [Atom.output, withGuest, AF.map_seq]
  rw [← Mor.seq_assoc (x.real.map _), p, Mor.seq_assoc]

lemma guest {d : Deal x y M} {e : Deal x z M} {j k}
    (f : IsoA (z.wire k) (y.wire j)) (ex : x.real.Exact)
    (m : ∀ i, d.mass i j = e.mass i k)
    (r : ∀ i ω, e.ker i k ω = (x.wire i ◁ₐ f.hom).pull (d.ker i j ω))
    {Ω} {u : d.OfferAt j} (hu : d.Offered Ω u) :
    e.Offered (j := k) Ω (u.withGuest f.hom) where
  pos i := hu.pos i
  assembly i := by
    rw [← m]
    refine recast_assembly_of (hu.assembly i) (x.real.iso ((tLeft _).iso f))
      (IsoA.refl _) (fun ω => ?_) (fun ω => ?_)
    · rw [r, ex.sub_pull]
      rfl
    · rw [withGuest_output, IsoA.refl_hom, Mor.seq_aid]
      rfl

end Offer

namespace Bond

lemma valid {b : Bond x z} (hb : b.Good)
    {d : Deal x y M} {bank} (hd : d.Good bank) :
    (b.cut d).Valid bank where
  bot k j := by simp only [cut, hd.bot, Mor.pull_top]
  sup k j a a' := by simp only [cut, hd.sup, Mor.pull_inf]
  credit _ _ _ := hd.closed.pull _ _ (hd.credit ..)
  lifts j Ω := by
    obtain ⟨_, hu⟩ := hd.lifts j Ω
    exact ⟨_, Arch.offered hb.arch hd.left_complete hu fun k =>
      ⟨_, b.compare k,rfl,fun _ => hb.cast ..⟩⟩
  swap_lifts k Ω := by
    obtain ⟨_, hu⟩ := hd.swap_lifts (b.pick k) Ω
    exact ⟨_, Offer.guest (b.wire k) hd.right.scale.exact (fun _ => rfl) (b.flip d k) hu⟩

end Bond

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
