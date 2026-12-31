module

public import OAI.NumberTheory.Langlands.Sprig

/-!
# Passive rotors

Propel the *high* packet region as the image of a passive idempotent.
Rotor on the ambient wire of one grade; this will be bundled for packets and
for whole systems. We need **no** specializability (ink predicate)
for these projectors.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace BiproData

variable {C : Ac.{0}} {J : Type} [Fintype J] {X Y : J → C}
variable (x : BiproData X) (y : BiproData Y) (f : ∀ j, Mor (X j) (Y j))

/-- Zip an array of arrows between prescribed biproducts. -/
def pmZip : Mor x.obj y.obj := ∑ j, x.proj j ≫ₐ f j ≫ₐ y.incl j

lemma pmZip_proj (j) :
    x.pmZip y f ≫ₐ y.proj j = x.proj j ≫ₐ f j := by
  rw [pmZip, Mor.sum_seq, Finset.sum_eq_single j]
  · simp only [Mor.seq_assoc, y.diag, Mor.seq_aid]
  · intro i _ h; simp only [Mor.seq_assoc, y.off h, Mor.seq_zero]
  · simp

lemma pmZip_incl (j) :
    x.incl j ≫ₐ x.pmZip y f = f j ≫ₐ y.incl j := by
  rw [pmZip, Mor.seq_sum, Finset.sum_eq_single j]
  · rw [← Mor.seq_assoc, x.diag, Mor.aid_seq]
  · intro i _ h; rw [← Mor.seq_assoc, x.off h.symm, Mor.zero_seq]
  · simp

end BiproData

namespace LatticeModifications.Coat

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} (c : Coat R) (g : G)

def bleeder : Mor (c.B.v g) (R.v g) := c.π.app g ≫ₐ c.ρ g

def rotor : Mor (c.B.v g) (c.B.v g) :=
  aid _ + (c.bleeder g ≫ₐ c.i.app g - c.π.app g) ≫ₐ c.σ g

lemma rotor_π : c.rotor g ≫ₐ c.π.app g = c.bleeder g ≫ₐ c.i.app g := by
  rw [rotor, Mor.add_seq, Mor.aid_seq, Mor.seq_assoc, c.σπ, Mor.seq_aid,
    add_sub_cancel]

variable [Abel C] (F : AF N C)

lemma bleeder_eq {x y}
    (h : F.map (c.i.app g) y = F.map (c.π.app g) x) :
    F.map (c.bleeder g) x = y := by
  rw [bleeder, AF.map_seq, Mor.seq_apply, ← h, ← Mor.seq_apply, ← F.map_seq,
    c.iρ, F.map_aid, Mor.aid_apply]

lemma rotor_eq {x y}
    (h : F.map (c.i.app g) y = F.map (c.π.app g) x) :
    F.map (c.rotor g) x = x := by
  rw [rotor, F.map_add, F.map_aid, F.map_seq, F.map_sub, F.map_seq,
    Mor.add_apply, Mor.aid_apply, Mor.seq_apply, Mor.sub_apply, Mor.seq_apply,
    c.bleeder_eq g F h, h, sub_self, Mor.map_zero, add_zero]

lemma rotor_pitch (x) :
    F.map (c.i.app g) (F.map (c.bleeder g) x) =
      F.map (c.π.app g) (F.map (c.rotor g) x) := by
  rw [← Mor.seq_apply, ← Mor.seq_apply, ← F.map_seq, ← F.map_seq, rotor_π]

lemma rotor_range :
    (F.map (c.rotor g)).range = (F.map (c.π.app g)).pull ((F.map (c.i.app g)).push ⊤) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Mor.mem_pull]
    exact ⟨_, trivial, c.rotor_pitch g F x⟩
  · intro x hx
    rw [Mor.mem_pull] at hx
    obtain ⟨y,-,h⟩ := hx
    exact ⟨x, c.rotor_eq g F h⟩

end LatticeModifications.Coat

namespace LatticeModifications.Coat.Ink.Adder

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G} {H : Heart} (e : b.Eye H)
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)
variable (p : Pkt b.N G)

def wheel :=
  (v.housing p).pmZip (v.housing p) fun j => (p.term j).aux ◁ₐ c.rotor (p.term j).g

def dump :=
  (v.housing p).pmZip (p.bipro R) fun j => (p.term j).aux ◁ₐ c.bleeder (p.term j).g

lemma packet_pitch (x) :
    (v.packet e p).q.has (e.eval.map (v.wheel p) x) (e.eval.map (v.dump p) x) := by
  apply (bundle_has ..).mpr
  intro j
  apply chart_has.mpr
  change e.eval.map _ (e.eval.map ((p.bipro R).proj j) (e.eval.map (v.dump p) x)) =
    e.eval.map _ (e.eval.map ((v.housing p).proj j) (e.eval.map (v.wheel p) x))
  rw [← Mor.seq_apply (e.eval.map (v.dump p)), ← Mor.seq_apply (e.eval.map (v.wheel p)),
    ← AF.map_seq, ← AF.map_seq, dump, wheel, BiproData.pmZip_proj, BiproData.pmZip_proj,
    AF.map_seq, AF.map_seq, Mor.seq_apply, Mor.seq_apply]
  exact c.rotor_pitch _ ((tLeft _).seq e.eval) _

lemma wheel_eq {x y} (h : (v.packet e p).q.has x y) :
    e.eval.map (v.wheel p) x = x := by
  apply bundle_ext (e.eval.mapBipro (v.housing p))
  intro j
  change e.eval.map ((v.housing p).proj j) (e.eval.map (v.wheel p) x) =
    e.eval.map ((v.housing p).proj j) x
  rw [← Mor.seq_apply, ← AF.map_seq, wheel, BiproData.pmZip_proj, AF.map_seq, Mor.seq_apply]
  exact c.rotor_eq _ ((tLeft _).seq e.eval) (chart_has.mp ((bundle_has ..).mp h j))

lemma dump_eq {x y} (h : (v.packet e p).q.has x y) :
    e.eval.map (v.dump p) x = y := by
  have he := v.packet_pitch e p x
  rw [v.wheel_eq e p h] at he
  exact Sq.uniq _ he h

lemma wheel_range :
    (e.eval.map (v.wheel p)).range = (v.packet e p).q.hi := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (Sq.mem_hi _).mpr ⟨_, v.packet_pitch e p x⟩
  · intro x hx
    obtain ⟨_,h⟩ := (Sq.mem_hi _).mp hx
    exact ⟨x,v.wheel_eq e p h⟩

lemma emit_pluck_dump {X} (u : b.Arr X (v.housing p).obj) :
    emit (v.pluck u) = u ≫ₐ b.F.map (v.dump p) := by
  apply (b.F.mapBipro (p.bipro R)).ext_in
  intro j
  change _ ≫ₐ b.F.map (p.proj R j) = _ ≫ₐ b.F.map ((p.bipro R).proj j)
  rw [pluck, emit_proj, Mor.seq_assoc, ← b.F.map_seq, dump, BiproData.pmZip_proj,
    b.F.map_seq, ← Mor.seq_assoc]
  rfl

end LatticeModifications.Coat.Ink.Adder
end OAI.NumberTheory.Langlands

end
end

/-!
# Uncapping the distinguished packet

Remove the paired unit auxiliaries and ambient singleton wrappers.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G} {H : Heart} (e : b.Eye H)
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)

def pmShrink {N : Ac.{0}} [Tensor N] (X : N) : IsoA ((tUnit _ ⊗ₒ tUnit _) ⊗ₒ X) X :=
  ((tRight X).iso (tLUnit _)).trans (tLUnit _)

lemma pmShrink_nat {N : Ac.{0}} [Tensor N] {X Y : N} (f : Mor X Y) :
    _ ◁ₐ f ≫ₐ (pmShrink Y).hom = (pmShrink X).hom ≫ₐ f := by
  change _ ◁ₐ f ≫ₐ (tLUnit _).hom ▷ₐ Y ≫ₐ _ =
    ((tLUnit _).hom ▷ₐ X ≫ₐ _) ≫ₐ f
  rw [← Mor.seq_assoc, wl_seq_wr, ← wr_seq_wl, Mor.seq_assoc, tLUnit_nat, Mor.seq_assoc]

abbrev pmPair (N : Ac.{0}) [Tensor N] (g h : G) : Pkt N G :=
  (Pkt.atom g (tUnit _)).mul (Pkt.atom h (tUnit _))

variable (g h : G)
abbrev pairRoom := v.housing (pmPair b.N g h)

def pairFocus : IsoA (v.pairRoom g h).obj ((tUnit _ ⊗ₒ tUnit _) ⊗ₒ c.B.v (g+h)) where
  hom := (v.pairRoom g h).proj ((),())
  inv := (v.pairRoom g h).incl ((),())
  hom_inv := by
    rw [← (v.pairRoom g h).total]
    exact Eq.symm (sum_only _ rfl fun | ((),()),h => (h rfl).elim)
  inv_hom := (v.pairRoom g h).diag _

variable {k : G}

def uncap (l : g+h = k) : IsoA (v.pairRoom g h).obj (c.B.v k) :=
  l ▸ (v.pairFocus g h).trans (pmShrink _)

lemma uncap_admits (l : g+h = k) : d.admits (b.F.iso (v.uncap g h l)) := by
  subst k
  constructor
  · change d.ok (b.F.map ((v.pairRoom g h).proj _ ≫ₐ (tLUnit _).hom ▷ₐ _ ≫ₐ _))
    rw [b.F.map_seq, b.F.map_seq, ← b.A.wr_passive]
    exact d.seq (v.proj ..) (d.seq (d.wr (d.lunit _) _) (d.lunit _))
  · change d.ok (b.F.map ((_ ≫ₐ (tLUnit _).inv ▷ₐ _) ≫ₐ (v.pairRoom g h).incl _))
    rw [b.F.map_seq, b.F.map_seq, ← b.A.wr_passive]
    exact d.seq (d.seq (d.lunit_inv _) (d.wr (d.lunit_inv _) _)) (v.incl ..)

lemma uncap_wheel (l : g+h = k) :
    v.wheel (pmPair b.N g h) ≫ₐ (v.uncap g h l).hom =
      (v.uncap g h l).hom ≫ₐ c.rotor k := by
  subst k
  change _ ≫ₐ (v.housing (pmPair b.N g h)).proj ((),()) ≫ₐ (pmShrink _).hom =
    ((v.housing (pmPair b.N g h)).proj ((),()) ≫ₐ (pmShrink _).hom) ≫ₐ _
  rw [← Mor.seq_assoc, wheel, BiproData.pmZip_proj, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (pmShrink_nat _)

lemma uncap_push (l : g+h = k) :
    (e.eval.map (v.uncap g h l).hom).push (v.packet e (pmPair b.N g h)).q.hi =
      (e.eval.map (c.rotor k)).range := by
  have epi : (e.eval.map (v.uncap g h l).hom).Epic :=
    (e.eval.iso (v.uncap g h l)).hom_epic
  rw [← wheel_range, ← Mor.range_seq, ← AF.map_seq, uncap_wheel,
    AF.map_seq, Mor.range_seq, epi.range, Mor.push_top]

lemma uncap_pluck {X} (a : b.Arr X (v.pairRoom g h).obj)
    (w : b.Arr X (R.v k)) (l : g+h = k)
    (hw : w = a ≫ₐ b.F.map (v.uncap g h l).hom ≫ₐ b.F.map (c.bleeder k)) :
    v.pluck a () ((),()) =
      (Car.mk (w ≫ₐ b.F.map (pmShrink (R.v k)).inv)).regrade
        (l.symm.trans (sub_zero _).symm) := by
  subst k w
  unfold pluck row
  congr 1
  apply Car.ext
  change (a ≫ₐ b.F.map _) ≫ₐ b.F.map (_ ◁ₐ c.bleeder (g+h)) =
    (a ≫ₐ b.F.map (_ ≫ₐ (pmShrink _).hom) ≫ₐ b.F.map (c.bleeder (g+h))) ≫ₐ b.F.map _
  simp only [Mor.seq_assoc, ← b.F.map_seq]
  rw [← Mor.seq_assoc (pmShrink _).hom, ← pmShrink_nat, Mor.seq_assoc, IsoA.hom_inv,
    Mor.seq_aid]
  rfl

lemma uncap_amplitude {X} (a : b.Arr X (c.B.v k)) (oa : d.ok a)
    (ha : (e.map a).range ≤
      (e.eval.map (c.π.app k)).pull ((e.eval.map (c.i.app k)).push ⊤))
    (s : d.Deep e) :
    d.Legal (g := k) (Car.mk ((a ≫ₐ b.F.map (c.bleeder k)) ≫ₐ b.F.map (tLUnit _).inv)) := by
  apply s.legal (d.seq oa (d.lunit_inv _))
  intro x
  apply chart_has.mpr
  have h := ha ⟨x,rfl⟩
  rw [Mor.mem_pull] at h
  obtain ⟨y,-,hy⟩ := h
  rw [Car.arr_mk, e.map_seq, e.map_seq, e.map_seq,
    e.map_passive, e.map_passive, e.map_passive, Mor.seq_apply, Mor.seq_apply, Mor.seq_apply,
    c.bleeder_eq k e.eval hy]
  apply (e.eval.iso (tLUnit _)).hom_monic
  change e.eval.map (tLUnit _).hom _ = e.eval.map (tLUnit _).hom _
  rw [← Mor.seq_apply, ← AF.map_seq, tLUnit_nat, ← Mor.seq_apply (e.eval.map (tLUnit _).inv),
    ← AF.map_seq, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  rw [← Mor.seq_apply _ (e.eval.map (tLUnit _).hom), ← AF.map_seq, tLUnit_nat,
    ← Mor.seq_apply (e.eval.map (tLUnit _).inv), ← AF.map_seq, ← Mor.seq_assoc,
    IsoA.inv_hom, Mor.aid_seq]
  exact hy

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder
