module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Dock
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation.Schedule

/-!
# Painted leaves and occupancy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}

namespace Leaf

variable (α : Localizer p) (c : I → Leaf F Z) (m : Modulation S) (tag : S → Z)

/-- Leaf exhibits label g. -/
def Shows (k : Leaf F Z) (g : S) := F.proj g = k.g⁻¹


structure Paint : Prop where
  seen i : ∃ g : S, (c i).Shows g
  occupied {i g} : (c i).Shows g → m.b g ≠ 0
  paint {i g} : (c i).Shows g → (c i).tag = tag g
  width {i j g g'} : (c i).x = (c j).x → (c i).Shows g → (c j).Shows g' →
    m.b g = m.b g' → (c i).amp = (c j).amp
  span i j : (c j).x - (c i).x ≤ m.D

/-- Sticker inequality for some exhibited label per leaf. -/
def Sticker (p : Nat.Primes) (r : Rates) :=
  ∀ i, ∃ g, (c i).Shows g ∧ m.portion p g + r.rate + 3*r.ε ≤ (c i).fee

structure Painted : Prop extends Paint c m tag, Island α c where
  draws {i g} : (c i).Shows g → ∀ {w}, w ∈ AbsGal.inertia ℚ_[p.val] →
    ∀ {h : S}, α.galMap w = h → m.b (h*g) ≠ 0 →
    ∃ j, (c i).x = (c j).x ∧ (c j).Shows (h*g)



variable {α c m tag} {i j : I}

lemma Shows.move {k k' : Leaf F Z} {g h : S} (hi : k.Shows g) {w}
    (he : α.galMap w = h) :
    k'.Shows (h*g) ↔ F.localProj α w = rot k k' := by
  change F.proj ((h : AbsGal ℚ) * g) = _ ↔ F.proj (α.galMap w) = _
  rw [he,map_mul,hi,rot,mul_inv_eq_iff_eq_mul]

lemma Shows.back {k k' : Leaf F Z} {g h : S} (hj : k'.Shows g) {w}
    (he : α.galMap w = h) (hm : F.localProj α w = rot k k') :
    k.Shows (h⁻¹*g) :=
  (hj.move (α:=α) (w:=w⁻¹) (by rw [map_inv,he]; rfl)).mpr (by rw [map_inv,hm]; simp [rot])

lemma Island.translate (s : Island α c) {g h : S} (hi : (c i).Shows g) {w}
    (he : α.galMap w = h) (hw : (basin F α).proj w = arc α c i j) :
    (c j).Shows (h*g) :=
  (hi.move he).mpr (by rw [← local_eq, hw, arc, (s.sea _ _).inc_turn])

namespace Painted

variable (s : Painted α c m tag) {ℓ n : ℕ}
include s

lemma pack_amp {w} {h : S} (he : α.galMap w = h) (hu : m.Invar h)
    (hx : (c i).x = (c j).x) (hw : (basin F α).proj w = arc α c i j) :
    (c i).amp = (c j).amp := by
  obtain ⟨g,hi⟩ := s.seen i
  exact s.width hx hi (s.translate hi he hw) (hu g).symm

lemma draw (i) {w} {h : S} (he : α.galMap w = h) (hu : m.Invar h)
    (hw : w ∈ AbsGal.inertia ℚ_[p.val]) {q}
    (ht : (basin F α).proj w ∈ (basin F α).tail q) :
    ∃ j, tight α c q i j ∧ arc α c i j = (basin F α).proj w := by
  obtain ⟨g,hi⟩ := s.seen i
  obtain ⟨j,hx,hj⟩ := s.draws hi hw he ((hu g).trans_ne (s.occupied hi))
  have e : arc α c i j = (basin F α).proj w :=
    turn_of _ _ _ ((local_eq ..).trans ((hi.move he).mp hj))
  exact ⟨j,⟨hx,e.symm ▸ ht⟩,e⟩

lemma step_pos (hx : (c i).x < (c j).x) :
    ∃ w n, m.Positive p w n ∧ F.localProj α w = rot (c i) (c j) := by
  obtain ⟨n,hn,he,_⟩ := (s.sea i j).forward hx
  obtain ⟨w,hw,hm⟩ := (s.sea i j).lift (j:=(n:ℤ)) (by rwa [Int.cast_natCast])
  exact ⟨w,n,⟨by simpa using hw,hn, by simpa [he,logPrime] using s.span i j⟩,hm⟩

lemma flat_of (hd : m.D < logPrime p) (i j : I) : (c i).x = (c j).x := by
  have h (i j : I) : ¬(c i).x < (c j).x := by
    intro he
    obtain ⟨_,n,hp,_⟩ := s.step_pos he
    exact hd.not_ge ((le_mul_of_one_le_left (logP_pos p).le
      (show 1 ≤ (n:ℝ) from by exact_mod_cast hp.pos)).trans hp.log_le)
  exact le_antisymm (not_lt.mp (h _ _)) (not_lt.mp (h _ _))

lemma level (o : m.Ordinary ℓ p n) : Level c n := by
  by_cases hn : n = 0
  · exact ⟨by positivity,.inr (s.flat_of (o.zero hn).1)⟩
  · exact level_high (by exact_mod_cast (Nat.pos_of_ne_zero hn))

lemma packed_o [LExt.Theory p] (o : m.Ordinary ℓ p n) :
    Packed α c n ((basin F α).tail n) := by
  refine ⟨s.toIsland,fun e => e.2,?_,?_⟩
  · intro i t ht
    obtain ⟨w,hw,rfl⟩ := show t ∈ (cut p n).map (basin F α).proj by rwa [LExt.proj_cut]
    exact s.draw i (by rfl) (o.invar α hw) (AbsGal.upperPlus_le_inertia _ _ hw) ht
  · intro i j e
    have ht := e.2; rw [← LExt.proj_cut] at ht
    obtain ⟨w,hw,he⟩ := ht
    exact s.pack_amp (w:=w) (by rfl) (o.invar α hw) e.1 he

variable {M : Mark S} (o : m.Marked ℓ p M)
include o

lemma jump_tax {g} (hi : (c i).Shows g) (hx : (c i).x < (c j).x) : 1 ≤ M.tax g := by
  obtain ⟨w,n,hp,he⟩ := s.step_pos hx
  have hj : (c j).Shows (o.split.loc α w * g) := (hi.move rfl).mpr he
  exact (one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le)).trans
    (o.jump α hp ⟨s.occupied hi,s.occupied hj⟩).2.1

lemma same_m (hx : (c i).x = (c j).x) :
    ∃ w ∈ M.J p, F.localProj α w = rot (c i) (c j) := by
  have he := (related_iff hx).mp (s.sea _ _)
  unfold bank at he
  rw [← F.map_localProj α] at he
  obtain ⟨w,hw,e⟩ := he
  obtain ⟨g,hi⟩ := s.seen i
  have hj : (c j).Shows (o.split.loc α w * g) := (hi.move rfl).mpr e
  exact ⟨w,o.inertia α hw ⟨s.occupied hi,s.occupied hj⟩,e⟩

lemma in_moor (hx : (c i).x = (c j).x) : arc α c i j ∈ moor (basin F α) M := by
  obtain ⟨w,hw,e⟩ := s.same_m o hx
  exact ⟨w,hw,(turn_of _ _ _ ((local_eq ..).trans e)).symm⟩

variable [LExt.Theory p]

lemma packed_m : Packed α c 0 (moor (basin F α) M) := by
  refine ⟨s.toIsland,fun e => s.in_moor o e.1,?_,?_⟩
  · intro i t ht
    have hg := moor_le ht
    obtain ⟨w,hw,rfl⟩ := ht
    exact s.draw i (by rfl) (o.invar α hw) (M.J_le _ hw) hg
  · intro i j e
    obtain ⟨w,hw,he⟩ := s.in_moor o e.1
    exact s.pack_amp (by rfl) (o.invar α hw) e.1 he

lemma packed_slip : Packed α c 1 (slip (basin F α) M) :=
  (s.packed_m o).crop zero_le_one

end Painted

variable {J : Type} (g : I → J) (j : J)

lemma Paint.packet (h : Paint c m tag) : Paint (packets g j c) m tag :=
  ⟨fun _ => h.seen _, h.occupied,h.paint,h.width, fun _ _ => h.span _ _⟩

lemma Sticker.packet {r : Rates} (h : Sticker c m p r) : Sticker (packets g j c) m p r :=
  fun _ => h _


variable (α c m tag)

/-- Complete painting before restricting to a branch. -/
structure Palette : Prop extends Paint c m tag where
  inj i j : (c i).x = (c j).x → (c i).g = (c j).g → i = j
  full i g : m.b g ≠ 0 → ∃ j, (c i).x = (c j).x ∧ (c j).Shows g

def branches : Setoid I where
  r i j := (c i).Related α (c j)
  iseqv := ⟨fun _ => Related.refl ..,Related.symm,Related.trans⟩

abbrev ship := Quotient.mk (branches α c)

lemma ship_eq {i j : I} :
    ship α c i = ship α c j ↔ (c i).Related α (c j) := Quotient.eq

variable {c m tag}

lemma Palette.shipment (hp : Palette c m tag) (j) :
    Painted α (packets (ship α c) j c) m tag := by
  refine ⟨hp.packet ..,⟨fun i k => (ship_eq α c).mp (i.prop.trans k.prop.symm),
    fun _ _ hx hg => Subtype.ext (hp.inj _ _ hx hg)⟩,?_⟩
  intro i g hi w hw t he hoc
  obtain ⟨k,hx,hk⟩ := hp.full i _ hoc
  have h : (c i).Related α (c k) := related_local hw ((hi.move he).mp hk) hx
  exact ⟨⟨k,((ship_eq ..).mpr h.symm).trans i.prop⟩,hx,hk⟩

end Leaf

namespace Port
open Leaf ArithmeticGeometry.Langlands.Marker
variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  (P : Port p F ι W) (α : Localizer p) (m : Modulation S) (tag : S → Tag ι W)
  (r : Rates) (l A B : ℝ)

structure Voyage [Fintype I] (c : I → BillLeaf F ι W) : Prop extends
    Leaf.Light c A B, Painted α c m tag where
  safe : P.Safe (bank F α) c r l
  sticker : Sticker c m p r

/-- Goal per branch. -/
def Sail : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {c : I → BillLeaf F ι W},
    P.Voyage α m tag r l A B c → P.Fair (bank F α) c r l

variable {P α m tag r l A B}

lemma Sail.fair [Fintype I] {c : I → BillLeaf F ι W} (s : P.Sail α m tag r l A B)
    (h : P.Safe (bank F α) c r l) (ha : Leaf.Light c A B)
    (hp : Palette c m tag) (hs : Sticker c m p r) :
    P.Fair (bank F α) c r l := by
  refine fair_packets (ship α c) (fun i j e => d_off (e ∘ (ship_eq ..).mpr)) (fun j => ?_)
  have : Nonempty (packet (ship α c) j) := ⟨⟨j.out,j.out_eq⟩⟩
  intro x
  exact s ⟨ha.restrict Subtype.val_injective, hp.shipment α j,h.packet .., hs.packet _ j⟩

end Port
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
