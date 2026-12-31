module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NWire.NeutralWire
public import OAI.NumberTheory.Langlands.ReturnCut
import OAI.NumberTheory.Langlands.WireSys.Polar
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Preparatory simulation with spectator

Given a polarization family in a limit, we use an interpretation
with spectator where all the simulation goals hold (and also the
positivity relations used in polarization). Any such simulation has
semiflat seeds, allowing arithmetic elimination.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open ArithmeticIntersections Arith Elim Filter
open scoped Ac

variable {O R : Arith}

structure Tag (I : O.N → Type) (B : O.B) where
  neutral : Bundle.Neutral B
  name : I neutral.inN

variable {I : O.N → Type}

def tag {X : O.N} (x : I X) : Tag I (O.nIncl X) :=
  ⟨O.neutral_ofN X,x⟩

variable [Full O]
variable {A : Type}

/-- A preliminary simulation. -/
structure Draft (l : Filter A) (lab : A → Lab I) (s : Size I)
    (m : Map O R) (H : R.Spectator)
    (t : Seeds (Tag I) (H.wire m.bundleT)) : Prop where
  clear {X} (x : I X) : (H.obj.tensor (m.bundle (O.ofN X))).Clear (t (tag x))
  rank {X} (x : I X) : rk (t (tag x)) = s x
  old {X} (x : I X) (z : Sb X) :
    (∀ᶠ a in l, (lab a).cut x = (tLeft (lab a).H).sub z) →
      H.broadcast m.bundleT (X := O.nIncl X) (m.g.sub (O.nGen.sub z)) = t (tag x)
  sends {X Y} (x : I X) (y : I Y) (g : Mor X Y) :
    (∀ᶠ a in l, ((lab a).H ◁ₐ g).push ((lab a).cut x) ≤ (lab a).cut y) →
      (H.wire m.bundleT).map (O.nIncl.map g) (t (tag x)) ≤ t (tag y)
  left {X Y} (x : I X) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).left x Y = (lab a).cut z) →
      (H.wire m.bundleT).ten.cyl (O.nIncl Y) (t (tag x)) = t (tag z)
  right {X Y} (y : I Y) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).right X y = (lab a).cut z) →
      (H.wire m.bundleT).ten.lcyl (O.nIncl X) (t (tag y)) = t (tag z)
  both {X Y} (x : I X) (y : I Y) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).cut z ≤ (lab a).left x Y ⊓ (lab a).right X y) →
      t (tag z) ≤ (H.wire m.bundleT).ten.rect (t (tag x)) (t (tag y))
  either {X Y} (x : I X) (y : I Y) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).cut z = (lab a).left x Y ⊔ (lab a).right X y) →
      t (tag z) =
        (H.wire m.bundleT).ten.cyl (O.nIncl Y) (t (tag x)) ⊔
        (H.wire m.bundleT).ten.lcyl (O.nIncl X) (t (tag y))

variable {l : Filter A} {lab : A → Lab I} {s : Size I}

theorem Draft.good {m : Map O R} {H : R.Spectator} {t : Seeds (Tag I) (H.wire m.bundleT)}
    (d : Draft l lab s m H t) (f : Family l lab s) :
    GoodSeeds m H t := by
  let W := H.wire m.bundleT
  let Named {B : O.B} (q : W.pred B) := ∃ x : Tag I B, t x = q
  have mass (X : O.N) : W.mass (O.nIncl X) = len O.N X :=
    (H.mass_wire ..).trans (m.rank_eq _)
  have either {X Y} (x : I X) (y : I Y) :
      Named (W.ten.cyl (O.nIncl Y) (t (tag x)) ⊔ W.ten.lcyl (O.nIncl X) (t (tag y))) ∧
      rk (W.ten.rect (t (tag x)) (t (tag y))) = rk (t (tag x)) * rk (t (tag y)) := by
    obtain ⟨z,sz,hz⟩ := f.either x y
    have e := d.either x y z hz
    refine ⟨⟨tag z, e⟩, ?_⟩
    apply add_left_cancel (a := rk (t (tag z)))
    conv_rhs =>
      rw [d.rank, d.rank, d.rank, sz, ← d.rank, ← d.rank, ← mass, ← mass]
    rw [e, TensorPP.rect, rk_sup_add_rk_inf, W.rk_cyl, W.rk_lcyl]
  have ind {X Y} (x : Tag I X) (y : Tag I Y) := (either x.name y.name).2
  have polar : W.Polar @Named := by
    constructor
    · rintro B _ ⟨x,rfl⟩
      obtain ⟨z,sz,hz⟩ := f.both x.name x.name
      refine ⟨tag z, eq_of_le_of_rk_ge (d.both x.name x.name z hz) ?_⟩
      rw [d.rank, sz, ← d.rank]
      exact (ind x x).le
    · rintro B _ ⟨x,rfl⟩
      exact (either x.name x.name).1
    · rintro B _ ⟨x,rfl⟩
      exact ind x x
  exact ⟨fun x => x.neutral, fun x => d.clear x.name,
    fun x => polar.semiflat ⟨x,rfl⟩, fun x y => sub_eq_zero.mpr (ind x y)⟩

/-- Resolve a draft simulation into a simulation in a strong extension,
with actual cuts in the neutral category there. -/
theorem Draft.film [Trimmed O] [Full R] [Trimmed R] [SeedAPI] (r : Resources O)
    {m : Map O R} (hm : m.Strong)
    {H : R.Spectator} {t : Seeds (Tag I) (H.wire m.bundleT)}
    (d : Draft l lab s m H t) (f : Family l lab s) :
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S) (n : Map O S) (hn : n.Strong),
      Nonempty (Film l lab s hn.neutral) := by
  obtain ⟨S,_,_,n,t',k⟩ := SeedAPI.eliminate r m hm H t (d.good f)
  have ex {X} (x : I X) : ∃ p : Sb (k.strong.neutral X), S.nGen.sub p = t' (tag x) :=
    (S.exists_sub_nGen_iff ..).mpr (k.clear _)
  choose p hp using @ex
  refine ⟨S, inferInstance, inferInstance, n, k.strong, ⟨p, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X x
    rw [← NWire.rank, hp]
    exact (k.rank _).trans (d.rank x)
  · intro X x z hz
    apply (S.isometry_sub_nGen _).injective
    rw [hp, NWire.old]
    exact (k.old _ _ (d.old x z hz)).symm
  · intro X Y x y g hg
    rw [← NWire.le, NWire.round, hp, hp]
    exact k.sends _ _ _ (d.sends x y g hg)
  · intro X Y x z hz
    apply (S.isometry_sub_nGen _).injective
    rw [NWire.left, hp, hp]
    exact k.cyl _ _ _ (d.left x z hz)
  · intro X Y y z hz
    apply (S.isometry_sub_nGen _).injective
    rw [NWire.right, hp, hp]
    exact k.lcyl _ _ _ (d.right y z hz)

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
