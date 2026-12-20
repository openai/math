/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta
public import OAI.NumberTheory.RankCircuits.HX.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z X' Y' Z' : H.Obj}
  {s : Obs G}

/-- Span. For lattice changes `i` will be mono onto the lattice;
`j` epi. -/
structure Portal (X X' : H.Obj) where
  src : H.Obj
  i : src ⟶ₕ X
  j : src ⟶ₕ X'

/-- Law's output space, helper for declaring instances. -/
abbrev lawSpace (α : Type*) {S : Space} [Law α S] := S

namespace Portal

abbrev space {κH : HX.Sig G} (H : HX G κH) :=
  (lawSpace H.Obj).prod (H.zoneSpace.prod H.zoneSpace)


instance : Law (Portal X X') (space H) :=
  Law.pull (β := Σ S, (S ⟶ₕ X) × (S ⟶ₕ X')) (fun p => ⟨p.src,p.i,p.j⟩)

instance : AllLegal (Portal X X') :=
  ⟨fun p I => ⟨legal_all p.src I, legal_all p.i I, legal_all p.j I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ H) := by
  legal_intro I X hX X' hX' S hS i hi j hj
  exact ⟨hS,hi,hj⟩

@[legal] theorem legal_src : Legal (@src G _ H) := by
  legal_intro I X hX X' hX' P hP
  exact hP.1

@[legal] theorem legal_i : Legal (@i G _ H) := by
  legal_intro I X hX X' hX' P hP
  exact hP.2.1

@[legal] theorem legal_j : Legal (@j G _ H) := by
  legal_intro I X hX X' hX' P hP
  exact hP.2.2

variable (P : Portal X X')

abbrev lattice := P.i.range
def cross (U : X.Sub) := U ⊓ P.lattice
def send (U : X.Sub) := P.j.image (P.i.preimage U)

@[legal] theorem legal_lattice : Legal (@lattice G _ H) := by unfold lattice; legal
@[legal] theorem legal_cross : Legal (@cross G _ H) := by unfold cross; legal
@[legal] theorem legal_send : Legal (@send G _ H) := by unfold send; legal

/-- Pair across span. -/
def Sees (x : X.El s) (x' : X'.El s) := ∃ z, P.i z = x ∧ P.j z = x'

theorem mem_send {U : X.Sub} {x' : X'.El s} :
    x' ∈ₕ P.send U ↔ ∃ x, x ∈ₕ U ∧ P.Sees x x' := by
  simp [send,Sees,hx_mem]

theorem mem_lattice {x : X.El s} :
    x ∈ₕ P.lattice ↔ ∃ x', P.Sees x x' := by
  simp [lattice,Sees,hx_mem]

theorem send_mono : Monotone P.send := by
  intro U V h
  exact P.j.image_mono (P.i.preimage_mono h)

theorem send_cross (U : X.Sub) : P.send (P.cross U) = P.send U := by
  unfold send
  congr 1
  ext x
  simp [cross,lattice]

theorem send_top (h : P.j.Surjective) : P.send ⊤ = ⊤ := by
  simp [send,h.range]

theorem zero : P.Sees (0 : X.El s) 0 := ⟨0, by simp⟩

def Maps (Q : Portal Y Y') (f : X ⟶ₕ Y) (f' : X' ⟶ₕ Y') :=
  ∀ ⦃x : X.El ⊤⦄ ⦃x' : X'.El ⊤⦄, P.Sees x x' → Q.Sees (f x) (f' x')

theorem maps_id : P.Maps P (Hom.id _) (Hom.id _) := by simp [Maps]
theorem maps_zero (Q : Portal Y Y') : P.Maps Q 0 0 := by simp [Maps,Q.zero]

variable {P}

namespace Sees
variable {x y : X.El s} {x' y' : X'.El s}

theorem lattice (h : P.Sees x x') : x ∈ₕ P.lattice :=
  P.mem_lattice.mpr ⟨_,h⟩

theorem send (h : P.Sees x x') {U : X.Sub} (hx : x ∈ₕ U) : x' ∈ₕ P.send U :=
  P.mem_send.mpr ⟨_,hx,h⟩

theorem add (hx : P.Sees x x') (hy : P.Sees y y') :
    P.Sees (x+y) (x'+y') := by
  obtain ⟨z,rfl,rfl⟩ := hx
  obtain ⟨w,rfl,rfl⟩ := hy
  exact ⟨z+w, by simp⟩

theorem neg (hx : P.Sees x x') : P.Sees (-x) (-x') := by
  obtain ⟨z,rfl,rfl⟩ := hx
  exact ⟨-z, by simp⟩

theorem unique (hx : P.Sees x x') (hi : P.i.Injective) (hy : P.Sees x y') : x' = y' := by
  obtain ⟨z,rfl,rfl⟩ := hx
  obtain ⟨w,e,rfl⟩ := hy
  rw [hi e]

end Sees

namespace Maps

variable {Q : Portal Y Y'} {R : Portal Z Z'}
  {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem add (hf : P.Maps Q f f') {g g'} (hg : P.Maps Q g g') :
    P.Maps Q (f+g) (f'+g') := by
  intro x x' h
  simpa using (hf h).add (hg h)

theorem neg (hf : P.Maps Q f f') : P.Maps Q (-f) (-f') := by
  intro x x' h
  simpa using (hf h).neg

theorem comp {g g'} (hg : Q.Maps R g g') (hf : P.Maps Q f f') :
    P.Maps R (g.comp f) (g'.comp f') := by
  intro x x' h
  simpa using hg (hf h)

theorem image (hf : P.Maps Q f f') {U : X.Sub} {V : Y.Sub}
    (h : f.image U ≤ V) :
    f'.image (P.send U) ≤ Q.send V := by
  rw [Hom.image_le_iff]
  intro x' hx
  obtain ⟨x,hx,e⟩ := P.mem_send.mp hx
  exact (hf e).send (Hom.map_mem h hx)

theorem lattice (hf : P.Maps Q f f') :
    f.image P.lattice ≤ Q.lattice := by
  rw [Hom.image_le_iff]
  intro x hx
  obtain ⟨x',e⟩ := P.mem_lattice.mp hx
  exact (hf e).lattice

theorem send_image (hf : P.Maps Q f f') (hi : Q.i.Injective)
    (U : X.Sub) (hu : U ≤ P.lattice) :
    Q.send (f.image U) = f'.image (P.send U) := by
  apply le_antisymm _ (hf.image le_rfl)
  rw [Sub.le_iff]
  intro y' hy'
  obtain ⟨y,hy,e⟩ := Q.mem_send.mp hy'
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
  obtain ⟨x',e'⟩ := P.mem_lattice.mp (hu hx)
  exact Hom.mem_image.mpr ⟨x',e'.send hx,(hf e').unique hi e⟩

end Maps

variable (P)

theorem leak_send (U V : X.Sub) : (P.send U).leak (P.send V) ≤ U.leak V :=
  (P.j.leak_image_le ..).trans (P.i.leak_preimage_le ..)

theorem send_sup (U V : X.Sub) (hu : U ≤ P.lattice) :
    P.send (U ⊔ V) = P.send U ⊔ P.send V := by
  refine le_antisymm ?_ (sup_le (P.send_mono le_sup_left) (P.send_mono le_sup_right))
  intro s x' hx'
  obtain ⟨x,hx,e⟩ := P.mem_send.mp hx'
  obtain ⟨u,hu',v,hv,rfl⟩ := Sub.mem_sup.mp hx
  obtain ⟨u',e'⟩ := P.mem_lattice.mp (hu hu')
  have k := e'.neg.add e
  rw [neg_add_cancel_left] at k
  exact Sub.mem_sup.mpr ⟨_,e'.send hu',_,k.send hv,by simp⟩

theorem image_preimage (U : X.Sub) :
    P.i.image (P.i.preimage U) = P.cross U := by
  rw [P.i.image_preimage, inf_comm]; rfl

theorem dim_send (hi : P.i.Injective) (U : X.Sub) :
    (P.send U).dim = (P.cross U).leak (P.i.image P.j.ker) := by
  rw [send,← Sub.leak_bot,P.j.leak_image,
    ← P.image_preimage,P.i.leak_image,hi.preimage_image]; rfl

theorem leak_send_eq (U V : X.Sub) (hv : P.i.image P.j.ker ≤ V) :
    (P.send U).leak (P.send V) = (P.cross U).leak V := by
  rw [send,send,P.j.leak_image,P.j.preimage_image,
    ← P.image_preimage,P.i.leak_image]
  rw [sup_eq_right.mpr (Hom.image_le.mp hv)]

variable {P} {Q : Portal Y Y'} {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Maps.pass (hf : P.Maps Q f f') (hi : Q.i.Injective)
    (U : X.Sub) (V : Y.Sub) :
    Q.send (f.pass (P.cross U) (Q.cross V)) = f'.pass (P.send U) (Q.send V) := by
  unfold Hom.pass
  rw [Q.send_sup _ _ ((f.image_mono (show P.cross U ≤ P.lattice from inf_le_right)).trans hf.lattice),
    hf.send_image hi (P.cross U) inf_le_right, send_cross, send_cross]

theorem Maps.cross_stop (hf : P.Maps Q f f')
    (U : X.Sub) (V : Y.Sub) :
    P.cross (f.stop U V) = f.stop (P.cross U) (Q.cross V) := by
  ext x
  simp [cross]
  exact ⟨fun ⟨⟨hx,hv⟩,hp⟩ => ⟨⟨hx,hp⟩,hv,Hom.map_mem hf.lattice hp⟩,
    fun ⟨⟨hx,hp⟩,hv,_⟩ => ⟨⟨hx,hv⟩,hp⟩⟩

/-- Change in the two deficits on restricting to lattices and
projecting across portals. -/
theorem Maps.grade (hf : P.Maps Q f f') (hi : Q.i.Injective)
    (U K : X.Sub) (V Z : Y.Sub) (hz : f.pass U V ≤ Z) :
    (P.cross U).dim + (Q.cross V).dim +
      (Q.send Z).leak (f'.pass (P.send U) (Q.send V)) ≤
    (P.cross K).dim + (Q.cross Z).dim + (f.stop U V).leak K := by
  have hpass : f.pass (P.cross U) (Q.cross V) ≤ Q.cross Z := by
    refine le_inf ((f.pass_mono inf_le_left inf_le_left).trans hz) ?_
    exact sup_le ((f.image_mono inf_le_right).trans hf.lattice) inf_le_right
  have hp := Q.leak_send (Q.cross Z) (f.pass (P.cross U) (Q.cross V))
  rw [Q.send_cross,hf.pass hi] at hp
  have e : (Q.cross Z).leak (f.pass (P.cross U) (Q.cross V)) =
      (Q.cross Z).dim - (f.pass (P.cross U) (Q.cross V)).dim := by
    rw [Sub.leak, inf_of_le_right hpass]
  have hst : (P.cross (f.stop U V)).leak (P.cross K) ≤ (f.stop U V).leak K := by
    simpa [cross] using (f.stop U V).leak_inf_le P.lattice K P.lattice
  rw [hf.cross_stop] at hst
  cash only [hp,e,hst,(f.stop (P.cross U) (Q.cross V)).dim_le_add_leak (P.cross K),
    f.dim_stop_pass (P.cross U) (Q.cross V)]

end Portal
end OAI.NumberTheory.RankCircuits.Square
