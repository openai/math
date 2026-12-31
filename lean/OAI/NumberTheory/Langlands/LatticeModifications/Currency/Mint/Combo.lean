module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pack

/-!
# Comparisons on a packed mint are sums of comparisons (P4 Gauges)

Stamp a grid with gauges **at individual points**. Pack gives batch
wires and gauges as direct sums; here we verify that the actual
comparisons on spectators are sums too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {R S E : Ac.{0}} [Tensor R] [Abel R] [Measured R]
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {t : Tax R S} {s : Pocketlet T r} {v : Venue.{0} d r}

omit [Abel E] [Measured E] in
private lemma compose (A : Active F) (a : R)
    {U U' : R} {V V' : S} {W W' : E}
    (e : Mor U U') (c : Mor V V')
    {δ : Mor (F (t U)) (F V)} {δ' : Mor (F (t U')) (F V')}
    {q : Mor W W'} {m : Mor (F (V ⊗ₒ t a)) W} {m' : Mor (F (V' ⊗ₒ t a)) W'}
    (h : δ ≫ₐ F.map c = F.map (t.map e) ≫ₐ δ')
    (hq : m ≫ₐ q = F.map (c ▷ₐ t a) ≫ₐ m') :
    (F.map (t.mul U a).inv ≫ₐ A.wr δ (t a) ≫ₐ m) ≫ₐ q =
      F.map (t.map (e ▷ₐ a)) ≫ₐ F.map (t.mul U' a).inv ≫ₐ A.wr δ' (t a) ≫ₐ m' := by
  have he : (t.mul U a).inv ≫ₐ t.map e ▷ₐ t a =
      t.map (e ▷ₐ a) ≫ₐ (t.mul U' a).inv := by
    apply (t.mul U' a).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, t.mul_nat_right, IsoA.inv_hom_seq,
      IsoA.inv_hom, Mor.seq_aid]
  rw [Mor.seq_assoc, Mor.seq_assoc, hq, ← Mor.seq_assoc (A.wr δ _),
    ← A.wr_passive, ← A.wr_seq, h, A.wr_seq, A.wr_passive, Mor.seq_assoc]
  rw [← Mor.seq_assoc (F.map _), ← F.map_seq, he, F.map_seq, Mor.seq_assoc]

/-- A pencil edge inherits the spectator square after gauging. -/
theorem style_edge {v' : Venue d r} (x : Mint t v') {i j : x.ix}
    (e : Mor (x.wire i) (x.wire j))
    (c : Mor (v'.hall.wire (x.idx i)) (v'.hall.wire (x.idx j)))
    {g : AT (v'.hall.view (x.idx i)) (v'.hall.view (x.idx j))}
    (h : (x.twist i).hom ≫ₐ F.map c = F.map (t.map e) ≫ₐ (x.twist j).hom)
    (hc : Bus.Edge (v'.hall.bus (x.idx i)) (v'.hall.bus (x.idx j)) c g) :
    Bus.Edge (x.lodge.down.bus i) (x.lodge.down.bus j) e g :=
  fun a => compose A a e c h (hc (t a))

variable (x : Mint.{0,0} t (s.shrink v))

theorem pack_compare {I : Type} [Finite I] (f : I → x.ix) :
    (x.pack.lodge.down.atom (Batch.sum f)).compare =
      (x.lodge.down.batch.atom (Batch.sum f)).compare := by
  refine AI.ext fun a => bipro.ext_in fun i => ?_
  refine Eq.trans ?_ (Atom.weigh_proj (fun j => x.lodge.down.atom (f j)) a i).symm
  exact compose A a _ _ (x.proj f i)
    (Atom.weigh_proj (fun j => v.hall.atom (x.idx (f j))) (t a) i)

theorem pack_atom (b : Batch x.lodge.down) :
    x.pack.lodge.down.atom b = x.lodge.down.batch.atom b := by
  cases b with
  | unit _ => rfl
  | sum f => exact congrArg (Atom.mk _ _) (x.pack_compare f)

theorem pack_down :
    x.pack.lodge.down = x.lodge.down.batch :=
  congrArg (Hall.mk _ _) (funext x.pack_atom)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint
