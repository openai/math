module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Gate
import OAI.NumberTheory.Langlands.AG.Trivial

/-!
# Local vanishing on a side; gate curvature comparisons on a model
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG


open _root_.CategoryTheory Set
section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {L M : EPicR G} {S T : Set X.Pt}

/-- The class belongs to the lineality of the weak cone at every point
of S. -/
def Still (L : EPicR G) (S : Set X.Pt) : Prop :=
  ∀ b : G.Bill, b.pt ∈ S → b.eval L = 0

namespace Still

lemma zero (G : GD X) (S) : Still (0 : EPicR G) S := fun b _ => map_zero b.eval

lemma mono (h : Still L S) (g : T ⊆ S) : Still L T := fun b e => h b (g e)

lemma add (h : Still L S) (g : Still M S) : Still (L+M) S :=
  fun b e => by rw [map_add,h b e,g b e,add_zero]

lemma neg (h : Still L S) : Still (-L) S :=
  fun b e => by rw [map_neg,h b e,neg_zero]

lemma smul (h : Still L S) (r : ℝ) : Still (r • L) S :=
  fun b e => by rw [map_smul,h b e,smul_zero]

lemma weakAt (h : Still L S) {x} (hx : x ∈ S) : L ∈ G.weakAt x :=
  fun b he => (h b (he.symm ▸ hx)).ge


lemma pull {f : Y ⟶ X} (F : H.Map G f) (h : Still L S) :
    Still (EPicR.pull F L) (Space.ptMap f ⁻¹' S) := by
  intro b hb
  change b.eval (GD.linePull F L) = 0
  rw [← GD.Bill.push_eval]
  exact h _ (by rwa [GD.Bill.push_pt])

lemma of_pull (c : IsClosed S) (s : G.Stable S)
    (h : ∀ b : G.Bill, range (Space.ptMap b.f) ⊆ S → EPicR.pull b.map L = 0) :
    Still L S := by
  intro b hb
  change b.charge (EPicR.pull b.map L) = 0
  rw [h b (b.principal.range_subset b.map c s hb),map_zero]


lemma zero_of_shade_univ (h : L.Shade univ) : L = 0 := by
  obtain ⟨n,hn,_,e,J,rfl,s,hs,u⟩ := h
  have z : J.cls = 0 := by
    have : IsIso hs.hom.hom :=
      QC.Sec.isIso_hom_of_univ (L := J.val) s u
    have := EQC.isIso_of_isIso_hom hs.hom
    rw [← ELine.cls_one,ELine.cls_eq_iff]
    exact ⟨(asIso hs.hom).symm⟩
  rw [z,map_zero] at e
  rw [← Nat.cast_smul_eq_nsmul ℝ] at e
  exact (smul_eq_zero.mp e).resolve_left (by positivity)

lemma of_shade (h : L.Shade T) (c : IsClosed S) (s : G.Stable S) (sub : S ⊆ T) :
    Still L S :=
  of_pull c s fun b g => zero_of_shade_univ (by
    rw [← preimage_eq_univ_iff.mpr (g.trans sub)]
    exact h.pull b.map)

end Still
end

variable {R : Roster} {S : Shape R} {B : Bunker S} {i : B.I}
variable {L : B.Line i} {a b : B.Site → ℝ}

/-- Weak on an entire side. -/
def Calm (B : Bunker S) (i) (a : B.Site → ℝ) (L : B.Line i) : Prop :=
  ∀ x ∈ B.side i a, L ∈ (B.M i).special.gd.weakAt x


/-- Special class of a fee (if modeled here). -/
def toll (B : Bunker S) (i : B.I) (a : B.Site → ℝ) := (B.M i).cl (B.rep i a)

namespace Policy
variable (p : B.Policy)
include p

lemma calm_pull {j f} (hf : f ∈ B.moves i j) (ha : B.Jamb i a) (g : B.Calm i a L) :
    B.Calm j a (EPicR.pull f.map L) := by
  intro x hx
  rw [p.side_move ha hf] at hx
  exact GD.weakAt_pull f.map x (g _ hx)

lemma still_shade (ha : B.Jamb i a) {U} (h : EPicR.Shade L U)
    (g : B.side i a ⊆ U) : Still L (B.side i a) :=
  Still.of_shade h ((p.day i).closed ha.eff) ((p.day i).stable ha.eff) g

lemma toll_shade (ha : B.Jamb i a) :
    (B.toll i a).Shade (B.side i a)ᶜ :=
  (p.day i).shade ha.eff

lemma still_toll (ha : B.Jamb i a) (hb : B.Jamb i b) (h : ∀ s, 0 < a s → ¬0 < b s) :
    Still (B.toll i b) (B.side i a) :=
  p.still_shade ha (p.toll_shade hb) (disjoint_left.mp (p.side_disjoint ha hb h))

lemma toll_add (ha : B.Has i a) (hb : B.Has i b) :
    B.toll i (a+b) = B.toll i a + B.toll i b := by
  unfold toll
  rw [p.rep_add ha hb,map_add]

lemma toll_sub (ha : B.Has i a) (hb : B.Has i b) :
    B.toll i (a-b) = B.toll i a - B.toll i b := by
  unfold toll
  rw [p.rep_sub ha hb,map_sub]

lemma toll_smul (ha : B.Has i a) (r : ℝ) :
    B.toll i (r • a) = r • B.toll i a := by
  unfold toll
  rw [p.rep_smul ha,map_smul]

lemma toll_const (i : B.I) (r : ℝ) : B.toll i (fun _ => r) = 0 := by
  unfold toll
  rw [p.rep_eq (p.fee_const i r),map_smul,Farm.cl_scalar,smul_zero]

lemma toll_pull {j f} (hf : f ∈ B.moves i j) (ha : B.Has i a) :
    EPicR.pull f.map (B.toll i a) = B.toll j a := by
  unfold toll
  rw [p.rep_move ha hf,(p.transfer hf).cl]

lemma weakAt_toll {x s} (c : B.Clasp i x s)
    (ha : B.Has i a) (h : 0 ≤ a) (hs : a s = 0) :
    B.toll i a ∈ (B.M i).special.gd.weakAt x :=
  c.free ((p.fee_nonneg _).mp (by rwa [ha])) (by rwa [ha])

lemma discount {x s} (c : B.Clasp i x s) (ha : B.Has i a) (hb : B.Has i b)
    (h : a ≤ b) (hs : a s = b s) (g : L - B.toll i b ∈ (B.M i).special.gd.weak) :
    L - B.toll i a ∈ (B.M i).special.gd.weakAt x := by
  have w := p.weakAt_toll c (hb.sub ha) (sub_nonneg.mpr h) (sub_eq_zero.mpr hs.symm)
  rw [p.toll_sub hb ha] at w
  simpa only [sub_add_sub_cancel] using add_mem (GD.mem_weak_iff.mp g x) w

lemma inf_weak (ha : B.Has i a) (hb : B.Has i b) (hm : B.Has i (a ⊓ b))
    (wa : L - B.toll i a ∈ (B.M i).special.gd.weak)
    (wb : L - B.toll i b ∈ (B.M i).special.gd.weak) :
    L - B.toll i (a ⊓ b) ∈ (B.M i).special.gd.weak := by
  refine GD.mem_weak_iff.mpr fun x => ?_
  obtain ⟨s,c⟩ := p.clasp i x
  rcases le_total (a s) (b s) with h | h
  · exact p.discount c hm ha inf_le_left (min_eq_left h) wa
  · exact p.discount c hm hb inf_le_right (min_eq_right h) wb

lemma calm_discount {d} (hd : B.Jamb i d)
    (ha : B.Has i a) (hb : B.Has i b)
    (wa : B.Calm i d (L - B.toll i a))
    (wb : L - B.toll i b ∈ (B.M i).special.gd.weak)
    (h : a ≤ b) (g : ∀ s, d s = 0 → a s = b s) :
    L - B.toll i a ∈ (B.M i).special.gd.weak := by
  refine GD.mem_weak_iff.mpr fun x => ?_
  obtain ⟨s,c⟩ := p.clasp i x
  rcases (hd.nonneg s).eq_or_lt with z|pos
  · exact p.discount c ha hb h (g _ z.symm) wb
  · exact wa _ ((c.side hd).mpr pos)

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
