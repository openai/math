module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recast
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Keys from equality of lengths

Use category of pocket active arrows, and battery for complement,
to embed in a specified number of units. Uniform number
allows step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac

def Opens {C : Ac.{0}} (n : ℕ) (U X : C) : Prop :=
  ∃ (f : Fin n → Mor X U) (g : Fin n → Mor U X), ∑ i, (f i ≫ₐ g i) = aid X

section

variable {S E P : Ac.{0}} [Abel S] [Measured S] [AllLengths S]
    (G : AF S P)

def Shapely : Prop :=
  ∀ X Y : S, len S X = len S Y → Nonempty (IsoA (G X) (G Y))

lemma Shapely.opens (h : Shapely G) (n : ℕ) (X U : S) (hx : len S X ≤ n * len S U) :
    Opens n (G U) (G X) := by
  obtain ⟨Y,hy⟩ := AllLengths.exists_len (C := S) _ (sub_nonneg.mpr hx)
  let u : Fin n → S := fun _ => U
  obtain ⟨e⟩ := h (bip X Y) (bipro u) (by
    rw [Length.bip, hy, Length.apply_bipro, add_sub_cancel]
    simp [u])
  let l := G.map (bip.inl (X := X)) ≫ₐ e.hom
  let r : Mor (G (bipro u)) (G X) := e.inv ≫ₐ G.map bip.fst
  refine ⟨fun i => l ≫ₐ G.map (bipro.proj u i), fun i => G.map (bipro.incl u i) ≫ₐ r, ?_⟩
  simp only [Mor.seq_assoc l, ← Mor.seq_sum]
  simp only [← Mor.seq_assoc (G.map _) _ r, ← Mor.sum_seq, ← G.map_seq, ← G.map_sum,
    bipro.total, G.map_aid, Mor.aid_seq]
  dsimp only [l, r]
  rw [Mor.seq_assoc, IsoA.hom_inv_seq, ← G.map_seq, bip.inl_fst, G.map_aid]

namespace Pocket
variable [Tensor S] {F : AF S E} {A : Active F}
    {T : Store.{0}} (d : Stored T A) (r : T.Region)

omit [AllLengths S] in
theorem shapely (b : T.Bank r) (h : Shapely F) : Shapely (passive d r) := by
  intro X Y l
  obtain ⟨e⟩ := h X Y l
  obtain ⟨m,hm⟩ := b
  let p := d.moveIso m e
  exact ⟨⟨⟨p.hom,(d.supports_move ..).mono hm⟩,
    ⟨p.inv,(d.supports_move ..).mono hm⟩,
    forget_inj _ _ p.hom_inv, forget_inj _ _ p.inv_hom⟩⟩

variable [TensorMeasured S]

theorem opens (b : T.Bank r) (h : Shapely F) (n : ℕ) (X : S) (l : len S X ≤ n) :
    Opens n (unit d r) (passive d r X) :=
  (shapely d r b h).opens _ _ _ _ (by rwa [len_tUnit, mul_one])

theorem generates_shape (b : T.Bank r) (h : Shapely F) : Generates (unit d r) := by
  intro x
  obtain ⟨n,l⟩ := exists_nat_gt (len S (wire d r x))
  obtain ⟨f,g,hg⟩ := opens d r b h n _ l.le
  exact ⟨⟨n,f,g,hg⟩⟩

end Pocket
end
end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-!
## Year rows and sockets

General algebra: on taking one ranked step, our supported
pocket arrows should mostly change in the obvious way.
Package this property using arrows of the pocket in a
single year. This is for *constant* input, allowing the
same arrow to be repeated.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac
open Pocket Filter Recast

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]

variable {B : Ac.{0}} {G : AF H B} {W : Active G} {T₀ : Store.{0}}
    (D : Stored T₀ W) (R : T₀.Region)

abbrev Mouths (v w : world U H) :=
  ∀ i, Mor (passive D R (v.rep i)) (passive D R (w.rep i))

variable {E : Ac.{0}}
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} (d : Stored T A) (r : T.Region)

structure Socket where
  port (v w) : Mouths D R v w → Mor (passive d r v) (passive d r w)
  aid (v) : port v v (fun _ => aid _) = aid _
  seq (v w u f g) : port v w f ≫ₐ port w u g = port v u (fun i => f i ≫ₐ g i)
  sum (v w) {n : ℕ} (f : Fin n → Mouths D R v w) :
    ∑ j, port v w (f j) = port v w (fun i => ∑ j, f j i)
  cong (v w) {f g} : (∀ᶠ i in U.f, f i = g i) → port v w f = port v w g

namespace Socket

structure Blocks (v : world U H) where
  n : ℕ
  read : Fin n → Mouths D R v (tUnit _)
  run : Fin n → Mouths D R (tUnit _) v
  total : ∀ᶠ i in U.f, ∑ j, (read j i ≫ₐ run j i) = Langlands.aid _

theorem blocks [AllLengths H] (b : T₀.Bank R) (h : Shapely G) (v : world U H) :
    Nonempty (Blocks D R v) := by
  obtain ⟨m,hm⟩ := (plan U H).ok_rep v
  obtain ⟨n,hn⟩ := exists_nat_gt m
  have one i :
      ∃ (f : Fin n → Mor (passive D R (v.rep i)) (unit D R))
        (g : Fin n → Mor (unit D R) (passive D R (v.rep i))),
        len H (v.rep i) ≤ m → ∑ j, (f j ≫ₐ g j) = Langlands.aid _ := by
    by_cases k : len H (v.rep i) ≤ m
    · obtain ⟨f,g,hg⟩ := opens D R b h n _ (k.trans hn.le)
      exact ⟨f,g, fun _ => hg⟩
    · exact ⟨fun _ => 0,fun _ => 0,fun l => (k l).elim⟩
  choose f g ht using one
  exact ⟨⟨n,fun j i => f i j,fun j i => g i j,hm.mono ht⟩⟩

variable {D R d r} (s : Socket D R d r) {v : world U H}

def teethKeys (b : Blocks D R v) : Keys (unit d r) (passive d r v) where
  n := b.n
  inMap j := s.port _ _ (b.read j)
  outMap j := s.port _ _ (b.run j)
  total := by
    simp only [s.seq, s.sum]
    exact (s.cong _ _ b.total).trans (s.aid _)

abbrev face (v w : world U H) (f : Mouths D R v w) (i) :
    Mor (row d r v i) (row d r w i) :=
  s.port (diagonal U (v.rep i)) (diagonal U (w.rep i)) fun _ => f i

variable [Abel E] [Measured E] (z : Recast F)

/-- Raw column repetition criterion. -/
def Seated : Prop :=
  ∀ (v : world U H) (f : Mouths D R (tUnit _) v) (X : world U H),
    z.loc.map ((spool d r X).col (s.port _ _ f)) ≫ₐ (z.push (X ⊗ₒ v)).hom =
      (z.push X).hom ≫ₐ (z.source d r X).col (z.ok_src d r X v)
        (s.face (tUnit _) v f)

def teeth (h : s.Seated z) (b : Blocks D R v) : z.Teeth d r v where
  toKeys := s.teethKeys b
  inRow i j := s.face v (tUnit _) (b.read j) i
  outRow i j := s.face (tUnit _) v (b.run j) i
  totalRow := b.total.mono fun i hi => by
    simp only [face, s.seq, s.sum]
    exact (s.cong _ _ (Eventually.of_forall fun _ => hi)).trans (s.aid _)
  compares j := h v (b.run j)

abbrev Yearwords (D : Stored T₀ W) (R : T₀.Region) := I → Mor (unit D R) (unit D R)
abbrev yearly (u : Yearwords (I := I) D R) : Mor (unit d r) (unit d r) :=
  s.port (tUnit _) (tUnit _) u

theorem tune (h : s.Seated z)
    (P : Mor (unit d r) (unit d r) → (I → Mor (unit d r) (unit d r)) → Prop)
    (rep : ∀ u, P (s.yearly u) (fun i => s.yearly (fun _ => u i)))
    (b : Blocks D R v) :
    ∃ t : z.Teeth d r v, ∀ j l, P (t.outMap j ≫ₐ t.inMap l) (fun i => t.outRow i j ≫ₐ t.inRow i l) := by
  refine ⟨s.teeth z h b, fun j l => ?_⟩
  change P (s.port _ _ (b.run j) ≫ₐ s.port _ _ (b.read l))
    (fun i => s.face _ v (b.run j) i ≫ₐ s.face v _ (b.read l) i)
  simp only [face, s.seq]
  exact rep (fun i => b.run j i ≫ₐ b.read l i)

end Socket
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
