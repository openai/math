module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Opera
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Prologue to a horizontal road

We reserved a static role in the peak wharf but outside the X wharf.
This means we can prefix *any* X packet without having to narrow the
tester. Here we fill the peak packet and compute its rank and label.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

lemma roles_apart {A C : I → Tokens} {m : UFrame I} {K K' : I → Supply.Kit}
    {F F' : Face} {r s : Roles I}
    (u : Usage m K F r A) (t : Usage m K' F' s C)
    (h : ∀ᶠ i in m.f, Disjoint (r i) (s i)) :
    ∀ᶠ i in m.f, Disjoint (A i) (C i) := by
  filter_upwards [u.roles,t.roles,h] with _ a b g
  exact Finset.disjoint_left.mpr (fun _ p q =>
    Set.disjoint_left.mp g (a _ p) (b _ q))

namespace Ticket

variable (t : Ticket o)

abbrev pal : Batch B.N :=
  Batch.word t.pref fun _ => tUnit _

@[instance_reducible]
def opening : Sheet B.N v.Yaw :=
  ⟨t.pal,⟨o.load t.a, fun i => (t.pref i).width, yaw v t.a⟩⟩

abbrev identity (_o : Opera x y v U w) :
    Legacy v.turret B v.Yaw v.Yaw := ⟨v.mask,.id _⟩

lemma opening_ok : PIT.Parcel B v.wheel v.wharf.roles t.opening := by
  have u : Usage _ _ _ v.wharf.roles _ :=
    { t.usage with roles := t.usage.roles.mono fun _ h _ g => (h _ g).1 }
  rw [← Batch.use_word t.pref (fun i => tUnit (B.N i))] at u
  refine ⟨⟨t.wide,u.toAllowed, Eventually.of_forall fun i j => ?_⟩,
    u, 1, Eventually.of_forall fun i => ?_⟩
  · dsimp only [opening,pal]
    rw [Batch.word_term]
    exact ⟨rfl,rfl⟩
  · simp [opening,pal]

@[instance_reducible]
def overture : o.Packet :=
  ⟨(identity o).sheet t.opening, by
    have g : WharfLe v.wharf v.wharf :=
      ⟨rfl,rfl,by rfl, Eventually.of_forall fun _ => le_rfl, Eventually.of_forall fun _ => le_rfl⟩
    exact ⟨g.parcel _ t.opening_ok,trivial⟩⟩

lemma safe (q : x.edict.Packet) :
    ∀ᶠ i in v.wheel.U.f, Disjoint (t.pref i) (q.val.box.use i) := by
  have u := q.ok.usage
  change Usage x.wharf.st.U _ _ _ _ at u
  rw [← o.left.uf] at u
  exact roles_apart t.usage u (Eventually.of_forall fun _ =>
    Set.disjoint_left.mpr fun _ h => h.2)

lemma fits : o.links.left.Fits t.overture := by
  intro q
  refine ⟨t.overture.ok.toParcel.mul
    (o.links.left.packet q).ok.toParcel ?_, trivial⟩
  have g := t.safe q
  conv at g => enter [1,i,1]; rw [← Batch.use_word t.pref (fun i => tUnit (B.N i))]
  exact (v.turret.snd _).eventually g

abbrev libretto (q : x.edict.Packet) : o.Packet :=
  o.links.left.prepend t.fits q

lemma value (q : x.edict.Packet) :
    (v.test o.P.bids).rank (t.libretto q) = x.test.rank q := by
  change limUnder v.st.U.f (weight _ (t.libretto q).val.box) = _
  apply Tendsto.limUnder_eq
  have l : Tendsto Prod.snd v.st.U.f x.wharf.st.U.f := by
    rw [← o.left.uf]
    exact v.turret.snd _
  apply (q.ok.toParcel.tends.comp l).congr'
  apply Eventually.of_forall
  intro i
  symm
  change weight B (t.pal.mul q.val.box) i.2 = weight B q.val.box i.2
  simp [weight_mul,pal]

lemma bill (q : x.edict.Packet) (b : ℚ) (wide : q.val.tag.width = b • step x)
    (flat : q.val.tag.yaw = 0) :
    (v.test o.P.bids).label (t.libretto q) = v.tick x y o.sat o.L t.a b := by
  change v.head.label (o.load t.a + q.val.tag.width)
    (yaw v t.a + o.north.yaw q.val.tag.yaw) = _
  rw [wide,flat,map_zero,add_zero,yaw,Mount.label_climb,Opera.load]
  have e : Sway.limitHom _ (Sway.const v.U t.a) = t.a := by simp
  rw [e,add_comm _ (b • step x),← add_assoc,← add_smul,step,step,← map_smul,← map_smul,
    map_add]
  rfl

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
