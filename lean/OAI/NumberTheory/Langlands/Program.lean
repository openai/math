module

public import OAI.NumberTheory.Langlands.Orch.Dresser
public import OAI.NumberTheory.Langlands.Gleam

/-!
# Dressed Halo criterion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open Active DG
open scoped Ac

lemma AF.thread {C D : Ac} {i : AF C D} {x y : C} {u v : D}
    {p : IsoA u (i x)} {q : IsoA v (i y)} {f : Mor u v}
    (k : ∃ r, i.map r = p.inv ≫ₐ f ≫ₐ q.hom) : i.Thread p q f := by
  obtain ⟨r,k⟩ := k
  exact ⟨r, by rw [k,raₐ% IsoA.hom_inv]⟩

namespace Orch.Dresser
variable {A C : Ac.{0}} [Tensor A] {F : AF A C}
  {D E : DGCat.{0}} [Stable D] [Stable E] {Q : Graph}
  {X : Q.Rep E.Obj} {i : AF E.triCat.ac D.triCat.ac}
  {S : Orch D.triCat.ac A} {T : Orch C A} {M : Type}
  {c : Camera S T M} {s : T.Sound}
  (d : Dresser c F X.seat i)
  {z : (ActionA.regular A).ModData (T.action s) F} (B : z.active.Bank)

/-- Availability of ambient proxies and blocks. -/
structure Ready : Prop extends d.Well B where
  rich : B.Rich
  badges (x a) : ∃ y, ∃ H : d.Badge B x a y, Clears B (d.live x) H.inv
  edges {x y} (r : Q.edge x y) :
    ∃ f, d.Matches (i.map (X.speak r)) f ∧
      Clears B (fun m => d.live x m ∧ d.live y m) f

def Records (v : Halo X i S) : Prop :=
  ∀ x a, ∃ H : d.Badge B x a (v.proxy x a),
    H.Realizes (v.via x a) ∧ Clears B (d.live x) H.inv

variable {d B}

lemma Ready.exists_records (e : d.Ready B) : ∃ v, d.Records B v := by
  choose y H t using e.badges
  choose V L using fun x a => e.toWell.realize (H x a)
  exact ⟨⟨y,V⟩,fun x a => ⟨_,L x a,t x a⟩⟩

lemma Ready.halo (e : d.Ready B) {v} (h : d.Records B v) : v.Good := by
  choose H L t using h
  constructor
  · intro x y r a
    obtain ⟨f,p,k⟩ := e.edges r
    exact AF.thread (e.toWell.lift ((L x a).edge (L y a) p)
      ((H x a).toHook.edge (H y a).toHook f ⟨_,p⟩ k))
  · intro x a b g
    exact AF.thread (e.toWell.lift ((L x a).cross (L x b) g)
      ((H x a).toHook.cross e.rich (H x b).toHook _ (B.map g)))
  · intro x a b
    exact AF.thread (e.toWell.lift ((L x a).chain (L _ b) (L x _))
      ((H x a).toHook.chain e.rich (H _ b).toHook (H x _).toHook (t x a)))
  · intro x
    apply AF.thread
    rw [IsoA.refl_hom,Mor.seq_aid]
    exact e.toWell.lift (L x _).unit (H x _).toHook.unit

lemma Ready.laws (e : d.Ready B) (x) : S.Laws (i (X.seat x)) :=
  e.clear.laws s (e.toWell.lit x)

/-- Any other badge realizing a proxy is also reached. -/
lemma Ready.near (e : d.Ready B) {v} (h : d.Records B v)
    (iso : ∀ {x y} (u : Mor x y), (i.map u).IsIso → u.IsIso)
    {x a y} {H : d.Badge B x a y} {g} (k : H.Realizes g) :
    i.Near (v.via x a) g := by
  obtain ⟨G,l,_⟩ := h x a
  obtain ⟨r,p⟩ := e.toWell.lift (l.cross k (aid a))
    (G.toHook.cross e.rich H.toHook _ (B.map _))
  rw [(e.laws x).id,Mor.aid_seq] at p
  have t := iso r (by rw [p]; exact (v.via x a).inv_isIso.seq g.hom_isIso)
  exact ⟨t.iso, by change _ ≫ₐ i.map r = _; rw [p,raₐ% IsoA.hom_inv]⟩

/-- Detector map on acted vertices realizing an active arrow. -/
def Shift {a b} (x) (u : Mor (F a) (F b)) (g : Mor (S.obj a (i (X.seat x)))
    (S.obj b (i (X.seat x)))) : Prop :=
  ∀ m, d.live x m →
    (c.obs m).map g ≫ₐ (c.bridge m).grow z (d.row x m) b =
      (c.bridge m).grow z (d.row x m) a ≫ₐ z.active.wl _ u

namespace Ready

variable (e : d.Ready B)
include e

lemma shift {v} (h : d.Records B v) {a b} (u : Mor (F a) (F b)) (hu : B.ok u) (x) :
    ∃ g, Shift (z := z) (d := d) x u g ∧ i.Thread (v.via x a) (v.via x b) g := by
  obtain ⟨H,l,_⟩ := h x a
  obtain ⟨G,k,_⟩ := h x b
  obtain ⟨r,p⟩ := H.toHook.cross e.rich G.toHook u hu
  refine ⟨(v.via x a).hom ≫ₐ i.map r ≫ₐ (v.via x b).inv, ?_, r, by simp [Mor.seq_assoc]⟩
  intro m t
  rw [AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,k.inv m t,
      raₐ% p m ((H.live m).mp t) ((G.live m).mp t),G.hom_inv m t,
      Mor.seq_aid,raₐ% l m t,raₐ% H.hom_inv m t]

lemma piece (x m) (p : d.live x m) (a) :
    Piece ((c.bridge m).grow z (d.row x m) a) := by
  obtain ⟨r,h⟩ := z.aug_piece (e.clean x m p).piece a
  let g := (c.bridge m).go a (i (X.seat x))
  exact ⟨r ≫ₐ g.inv, by
    erw [Bridge.grow,Mor.seq_assoc,raₐ% h]
    exact g.hom_inv⟩

lemma back {a b x} {u : Mor (F a) (F b)} {v g k}
    (u_v : u ≫ₐ v = aid _)
    (hg : Shift (z := z) (d := d) x u g) (hk : Shift (z := z) (d := d) x v k) :
    g ≫ₐ k = aid _ := by
  have l := e.clear.lit (e.toWell.lit x) a
  apply e.clear.sharp _ _ l l
  refine (e.high x).mono (fun m t => (e.piece x m t a).cancel ?_)
  rw [AF.map_seq,AF.map_aid,Mor.aid_seq,Mor.seq_assoc,hk m t,raₐ% hg m t,
      ← Active.wl_seq,u_v,Active.wl_aid,Mor.seq_aid]

lemma shift_iso {v} (h : d.Records B v) {a b} (u : IsoA (F a) (F b))
    (hu : B.ok u.hom) (hi : B.ok u.inv) (x) :
    ∃ g : IsoA _ _, Shift (z := z) (d := d) x u.hom g.hom ∧
      i.Thread (v.via x a) (v.via x b) g.hom := by
  obtain ⟨g,hg,l⟩ := e.shift h _ hu x
  obtain ⟨k,hk,_⟩ := e.shift h _ hi x
  exact ⟨⟨_,_,e.back u.hom_inv hg hk,e.back u.inv_hom hk hg⟩,hg,l⟩

open Filter

lemma shift_nat {a b} {u : Mor (F a) (F b)} {x y}
    {g k} (hg : Shift (z := z) (d := d) x u g) (hk : Shift (z := z) (d := d) y u k)
    {r f} (hr : d.Matches (x := x) (y := y) r f)
    (hf : ∀ m, d.live x m → d.live y m → z.active.Commute (f m) u) :
    (S.obj a).map r ≫ₐ k = g ≫ₐ (S.obj b).map r := by
  apply e.clear.sharp _ _ (e.clear.lit (e.toWell.lit _) a) (e.clear.lit (e.toWell.lit _) b)
  refine ((e.high x).and (e.high y)).mono (fun m ⟨p,q⟩ => (e.piece y m q b).cancel ?_)
  have t := (c.bridge m).grow_obj z (hr m p q)
  have n := hf m p q
  unfold Active.Commute at n
  rw [AF.map_seq,AF.map_seq,Mor.seq_assoc,hk m q,raₐ% t,Mor.seq_assoc _ _ ((c.bridge m).grow z _ b),
    t,raₐ% hg m p,n]

lemma gleam {v} (h : d.Records B v) (p : Mist) (a b : A)
    (u : p.I → IsoA (F a) (F b)) (hu : ∀ j, B.ok (u j).hom) (hi : ∀ j, B.ok (u j).inv)
    (edges : ∀ {x y} (r : Q.edge x y), ∃ f, d.Matches (i.map (X.speak r)) f ∧
      ∀ᶠ j in p.l, ∀ m, d.live x m → d.live y m → z.active.Commute (f m) (u j).hom) :
    v.Gleam p a b := by
  choose g t l using fun j => e.shift_iso h _ (hu j) (hi j)
  refine ⟨g,l,fun r => ?_⟩
  obtain ⟨f,hf,k⟩ := edges r
  exact k.mono (fun j => e.shift_nat (t j _) (t j _) hf)

end Ready
end Orch.Dresser
end OAI.NumberTheory.Langlands
