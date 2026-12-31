module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Money
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Point

/-!
# Pairing insertion coins

The same ambient rotor is available on both sides. Feed it through
the respective bills; these match by ticket, hence so do the fed
arrows by tensor compatibility. To turn the second fed arrow into
an exposed coin matching a first one, it suffices to transport
isomorphisms of rank-one objects, which we can do for a principal
Step if the eyes on the second side are fully faithful.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
open PIT Supply
open scoped Ac

set_option autoImplicit false
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {x : Costume E S}

theorem money_exposes (e : E.On) (h : x.Ready) (a : S.Record) (D : Tokens) :
    Exposes (money x a D) (feed x (x.bill a D)) := by
  let C := (beam x (E.currency a.tray D)).carrier
  have rc : x.B.rank C = 1 := (h.rank _).trans (e.rotor _).rank
  obtain ⟨i⟩ := (x.B.iso_iff ..).mpr (x.B.rank_unit.trans rc.symm)
  obtain ⟨o⟩ := (x.B.iso_iff (tUnit _ ⊗ₒ C) (tUnit _)).mpr
    (by rw [x.B.rank_tensor, rc, mul_one])
  exact Classical.epsilon_spec (p := (Exposes · (feed x (x.bill a D))))
    ⟨_,i.hom,o.hom,rfl,i.hom_isIso,o.hom_isIso⟩

theorem turned_of_exposes [Dust.ChartKit] (e : E.On) (h : x.Ready)
    {a : S.Record} (s : a.Sound) {D : Tokens} (d : D ⊆ a.tray.kit.tokens)
    (p : D.Plain) {m} (k : Exposes m (feed x (x.bill a D))) : Turned m := by
  obtain ⟨f,g⟩ := h.bill_split s d p
  refine ⟨_,_,trim x (x.bill a D), (tRUnit _).hom ≫ₐ f, ?_, x.B.rank_unit,
    beam x _, (e.rotor _).map _ h.rank, k⟩
  rw [trim, Mor.seq_assoc, ← Mor.seq_assoc f, g, Mor.aid_seq, IsoA.hom_inv]

variable [Serre.Available.{0}] {J : Type} {U : UFrame J} {j : J}

section

variable {B : Bench} {H : Heart} {B' : J → Bench} {H' : J → Heart}
variable {r : B.Eye H} {r' : ∀ i, (B' i).Eye (H' i)} {L : Lens r U r'}

/-- For the application the second eyes are given by identity functors. -/
def Lifts (r : B.Eye H) :=
  ∀ {X Y : B.N} (f : Mor (r.eval X) (r.eval Y)), ∃ g : B.Arr X Y,
    r.map g = f ∧ (f.IsIso → g.IsIso)

variable {X Y D : B.N} {X' Y' D' : ∀ i, (B' i).N}

private theorem lift_iso (h : U.f = pure j) (k : ∀ i, Lifts (r' i))
    (a : L.Cross X X') (b : L.Cross Y Y') {f : B.Arr X Y} (s : f.IsIso) :
    ∃ g, L.Rel a b f g ∧ (g j).IsIso := by
  have s : (r.map f).IsIso := r.view.map_isIso s
  obtain ⟨m,hm,im⟩ := (L.clasp a).exists_rel_iso (L.clasp b) h s
  choose g p q using fun i => k i (m i)
  refine ⟨g, ?_, q j im⟩
  rw [Lens.rel_iff, funext p]
  exact hm

private theorem expose_rel (h : U.f = pure j) (k : ∀ i, Lifts (r' i))
    {a : L.Cross X X'} {b : L.Cross Y Y'} {d : L.Cross D D'}
    {f g} (s : L.Pas a (L.tensor b d) f g)
    {m} (t : Exposes m f) :
    ∃ n, L.Rel L.unit b m n ∧ Exposes (n j) (g j) := by
  obtain ⟨i,o,rfl,hi,ho⟩ := t
  obtain ⟨u,ru,su⟩ := lift_iso h k L.unit a hi
  obtain ⟨v,rv,sv⟩ := lift_iso h k d L.unit ho
  refine ⟨fun l => cash (g l) (u l) (v l), ?_,u j,v j,rfl,su,sv⟩
  exact ru.seq (s.rel.seq ((rv.wl b).seq (L.runit b).rel))

end

theorem paired_money
    {T : Script} {y : Costume E T}
    {H H' : Heart} {r : x.B.Eye H} {r' : y.B.Eye H'}
    {L : Lens r U (fun _ => r')}
    (h : U.f = pure j) (k : Lifts r')
    (p : L.From x.wire (fun _ => y.wire))
    (e : E.On) (hx : x.Ready)
    {a : S.Record} {D : Tokens} {Y : J → y.B.N} {z : L.Cross ((x.gear a).v (deg D)) Y}
    {g} (s : L.Pas (p.cross (E.currency a.tray D)) z (x.bill a D) g) :
    ∃ n, L.Rel L.unit z (money x a D) n ∧ Exposes (n j) (feed y (g j)) := by
  let v := E.src (E.currency a.tray D)
  let c := p.cross v.carrier
  have hf : L.Pas c (L.tensor z (L.tensor L.unit c)) (feed x (x.bill a D))
      (fun i => feed y (g i)) :=
    ((p.map v.val).seq (p.mul _ _).inv).seq
      (((s.seq (L.runit_inv z)).wr c).seq (L.assoc z L.unit c))
  exact expose_rel h (fun _ => k) hf (money_exposes e hx a D)

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
