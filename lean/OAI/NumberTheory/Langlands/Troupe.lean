module

public import OAI.NumberTheory.Langlands.Active.Vault
public import OAI.NumberTheory.Langlands.Program
public import OAI.NumberTheory.Langlands.StorageCountable

/-!
# Vault certificate for the Dresser criterion

Badges need only cover spectators up to rank. We can twist by
isomorphisms from the seed bank.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open Active DG Filter
open scoped Ac

abbrev Store.stageMist (R : Store.{0}) [DirectedStore R] : Mist :=
  ⟨R.Region,R.tails,inferInstance,inferInstance⟩

namespace Orch.Dresser
variable {A C : Ac.{0}} [Tensor A] {F : AF A C}
  {D E : DGCat.{0}} [Stable D] [Stable E] {Q : Graph}
  {X : Q.Rep E.Obj} {i : AF E.triCat.ac D.triCat.ac}
  {S : Orch D.triCat.ac A} {T : Orch C A} {M : Type}
  {c : Camera S T M} {s : T.Sound}
  (d : Dresser c F X.seat i)
  {z : (ActionA.regular A).ModData (T.action s) F}
  {R : Store.{0}} (V : z.active.Vault R)

/-- Sufficient conditions on supports to obtain the action. -/
structure Troupe (r) (l : A → ℝ) : Prop extends d.Well (V.bank r) where
  deep : V.Deep l
  bank : R.Bank r
  rays (x) {m n} (t : c.test m n) : d.live x m → d.live x n → V.holds rᶜ (d.ray x t)
  badges (x a) : ∃ b y, ∃ H : d.Badge (V.bank r) x b y, l a = l b ∧
    ∀ m, d.live x m → V.holds ⊥ (H.inv m)
  edges {x y} (u : Q.edge x y) :
    ∃ f, d.Matches (i.map (X.speak u)) f ∧
      V.Thin r (fun m => d.live x m ∧ d.live y m) f

namespace Troupe
variable {d V} {r l} (e : d.Troupe V r l)
include e

variable {a b : A}

def twist {x y} (H : d.Badge (V.bank r) x b y) (u : IsoA (F a) (F b))
    (h : V.holds r u.hom) (k : V.holds r u.inv) :
    d.Badge (V.bank r) x a y where
  live := H.live
  hom m := z.active.wl _ u.hom ≫ₐ H.hom m
  inv m := H.inv m ≫ₐ z.active.wl _ u.inv
  hom_inv m p := by
    rw [Mor.seq_assoc,raₐ% H.hom_inv m p,← Active.wl_seq,u.hom_inv,Active.wl_aid]
  inv_hom m p := by
    rw [Mor.seq_assoc,← raₐ% Active.wl_seq,u.inv_hom,Active.wl_aid,Mor.aid_seq,H.inv_hom m p]
  natural {m n} t p q := by
    have c := V.commute (e.rays _ t p q) h disjoint_compl_left
    unfold Active.Commute at c
    rw [raₐ% c,H.natural t p q,Mor.seq_assoc]
  out_ p g := d.rack.of_eq (H.out_ _ ((V.bank r).seq k g)) fun m _ _ => by
    rw [Mor.seq_assoc,headOut,headOut,Active.wl_seq,Mor.seq_assoc]
  in_ p g := d.rack.of_eq (H.in_ _ ((V.bank r).seq g h)) fun m _ _ => by
    rw [headIn,headIn,Active.wl_seq]
    simp only [Mor.seq_assoc]

lemma ready : d.Ready (V.bank r) where
  toWell := e.toWell
  rich := e.deep.rich e.bank
  edges u := by
    obtain ⟨f,v,k⟩ := e.edges u
    exact ⟨f,v,e.deep.clears e.bank k⟩
  badges x a := by
    obtain ⟨b,y,H,w,p⟩ := e.badges x a
    obtain ⟨u,h,k⟩ := e.deep.iso e.bank w
    obtain ⟨t,-,ht,i⟩ := V.tiny _ k
    refine ⟨y,e.twist H u h k,e.deep.clears e.bank ⟨t,ht,fun m g => ?_⟩⟩
    exact V.mono le_sup_left _
      ((V.bank t).seq (V.mono bot_le _ (p _ g)) ((V.bank t).wl _ i))

lemma window (w : l a = l b) (t) : ∃ u : IsoA (F a) (F b),
    V.holds r u.hom ∧ V.holds r u.inv ∧ (R.Tiny t → V.holds (r \ t) u.hom) := by
  by_cases h : R.Tiny t
  · obtain ⟨u,v,k⟩ := e.deep.iso (e.bank.sdiff h) w
    exact ⟨u,V.mono sdiff_le _ v,V.mono sdiff_le _ k,fun _ => v⟩
  · obtain ⟨u,v,k⟩ := e.deep.iso e.bank w
    exact ⟨u,v,k,fun h' => (h h').elim⟩

lemma gleam [DirectedStore R] {v} (h : d.Records (V.bank r) v)
    (w : l a = l b) : v.Gleam R.stageMist a b := by
  choose u ok inv free using e.window w
  apply e.ready.gleam h R.stageMist a b u ok inv
  intro _ _ g
  obtain ⟨f,k,t,ht,p⟩ := e.edges g
  refine ⟨f,k,(ht.eventually_le.and R.eventually_tiny).mono ?_⟩
  exact fun _ h m x y => V.commute (p _ ⟨x,y⟩) (free _ h.2)
    ((disjoint_sdiff_self_right.mono_left h.1).sup_left (disjoint_compl_left.mono_right sdiff_le))

end Troupe
end Orch.Dresser
end OAI.NumberTheory.Langlands
