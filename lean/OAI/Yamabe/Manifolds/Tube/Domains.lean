module

public import OAI.Yamabe.Manifolds.Tube.Identification

namespace OAI

/-!
# Domains of smooth tube charts
-/

@[expose] public section

noncomputable section
open Set

namespace Yamabe.Manifolds

variable {A B X Y : Type*}

namespace Side

lemma zero_mem (s : Side) {r : ℝ} (hr : 0 < r) : 0 ∈ s.span r := by
  cases s
  · exact ⟨neg_lt_zero.mpr hr, le_rfl⟩
  · exact ⟨le_rfl, hr⟩
  · exact ⟨neg_lt_zero.mpr hr, hr⟩

lemma mono (s : Side) : Monotone s.span := by
  intro r R h x h' -- result lattice set
  cases s
  · exact ⟨lt_of_le_of_lt (neg_le_neg h) h'.1, h'.2⟩
  · exact ⟨h'.1, lt_of_lt_of_le h'.2 h⟩
  · exact ⟨lt_of_le_of_lt (neg_le_neg h) h'.1, lt_of_lt_of_le h'.2 h⟩

end Side

namespace Tube

lemma inv_embedding (t : Tube X Y) {z} (hz : z ∈ t.domain) : t.inv (t z) = z :=
  t.left_inv hz

lemma injOn (t : Tube X Y) : InjOn t.embedding t.domain :=
  t.left_inv.injOn

lemma mapsTo (t : Tube X Y) : MapsTo t.embedding t.domain t.range :=
  mapsTo_image _ _

lemma mapsTo_inv (t : Tube X Y) : MapsTo t.inv t.range t.domain := by
  rintro _ ⟨z, hz, rfl⟩
  rwa [t.inv_embedding hz]

lemma embedding_inv (t : Tube X Y) {x} (hx : x ∈ t.range) : t (t.inv x) = x := by
  rcases hx with ⟨z, hz, rfl⟩
  rw [t.inv_embedding hz]

lemma mem_domain {t : Tube X Y} {z} : z ∈ t.domain ↔ z.1 ∈ t.span :=
  and_iff_left (mem_univ _)

lemma zero_mem (t : Tube X Y) : 0 ∈ t.span :=
  t.side.zero_mem t.width_pos

lemma centralSlice_domain (t : Tube X Y) (y : Y) : (0, y) ∈ t.domain :=
  mem_domain.mpr t.zero_mem

lemma centralSlice_mem (t : Tube X Y) (y : Y) : t.centralSlice y ∈ t.seam :=
  ⟨_, rfl⟩

lemma inv_centralSlice (t : Tube X Y) (y : Y) : t.inv (t.centralSlice y) = (0, y) :=
  t.inv_embedding (t.centralSlice_domain _)

lemma centralSlice_inj (t : Tube X Y) : Function.Injective t.centralSlice := by
  intro y z h
  exact congrArg Prod.snd (t.injOn (t.centralSlice_domain y) (t.centralSlice_domain z) h)

lemma seam_subset (t : Tube X Y) : t.seam ⊆ t.range := by
  rintro _ ⟨y, rfl⟩
  exact t.mapsTo (t.centralSlice_domain _)

lemma embedding_mem_seam (t : Tube X Y) {z} (hz : z ∈ t.domain) : t z ∈ t.seam ↔ z.1 = 0 := by
  rcases z with ⟨a,b⟩
  constructor
  · rintro ⟨y,h⟩
    exact congrArg Prod.fst (t.injOn hz (t.centralSlice_domain y) h.symm)
  · rintro (rfl : a = _)
    exact t.centralSlice_mem b

end Tube

namespace Glue

variable (g : Glue A B X Y)

lemma leftTube_dom {z} : z ∈ g.leftTube.domain ↔ z ∈ g.tube.domain ∧ z.1 ≤ 0 := by
  rw [Tube.mem_domain, Tube.mem_domain]
  unfold Tube.span
  rw [g.leftTube_side, g.tube_side, g.leftTube_width]
  exact ⟨fun h => ⟨⟨h.1, h.2.trans_lt g.tube.width_pos⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

lemma rightTube_dom {z} : z ∈ g.rightTube.domain ↔ z ∈ g.tube.domain ∧ 0 ≤ z.1 := by
  rw [Tube.mem_domain, Tube.mem_domain]
  unfold Tube.span
  rw [g.rightTube_side, g.tube_side, g.rightTube_width]
  exact ⟨fun h => ⟨⟨(neg_lt_zero.mpr g.tube.width_pos).trans_le h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

lemma left_inj : Function.Injective g.left := g.left_inv.injective
lemma right_inj : Function.Injective g.right := g.right_inv.injective

lemma left_emb {z} (hz : z ∈ g.leftTube.domain) : g.left (g.leftTube z) = g.tube z :=
  g.left_eq hz
lemma right_emb {z} (hz : z ∈ g.rightTube.domain) : g.right (g.rightTube z) = g.tube z :=
  g.right_eq hz

lemma left_mid (y : Y) : g.left (g.leftTube.centralSlice y) = g.tube.centralSlice y :=
  g.left_emb (g.leftTube.centralSlice_domain _)
lemma right_mid (y : Y) : g.right (g.rightTube.centralSlice y) = g.tube.centralSlice y :=
  g.right_emb (g.rightTube.centralSlice_domain _)

lemma left_right {a b} (h : g.left a = g.right b) :
    ∃ y, a = g.leftTube.centralSlice y ∧ b = g.rightTube.centralSlice y := by
  have hx : g.left a ∈ g.tube.seam := by
    rw [← g.inter]
    exact ⟨⟨_,rfl⟩, ⟨_,h.symm⟩⟩
  rcases hx with ⟨y, hx⟩
  exact ⟨y, g.left_inj (hx.symm.trans (g.left_mid _).symm),
    g.right_inj ((hx.trans h).symm.trans (g.right_mid _).symm)⟩

lemma left_mem_right {a} : g.left a ∈ range g.right ↔ a ∈ g.leftTube.seam := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨y,rfl,_⟩ := g.left_right h.symm
    exact g.leftTube.centralSlice_mem _
  · rintro ⟨y,rfl⟩
    exact ⟨_, (g.right_mid y).trans (g.left_mid y).symm⟩

lemma right_mem_left {b} : g.right b ∈ range g.left ↔ b ∈ g.rightTube.seam := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨y,_,rfl⟩ := g.left_right h
    exact g.rightTube.centralSlice_mem _
  · rintro ⟨y,rfl⟩
    exact ⟨_, (g.left_mid y).trans (g.right_mid y).symm⟩

lemma cases (x : X) : x ∈ range g.left ∨ x ∈ range g.right := by
  change x ∈ range g.left ∪ range g.right
  rw [g.cover]
  exact mem_univ _

lemma tube_mem_left {z} (hz : z ∈ g.tube.domain) :
    g.tube z ∈ range g.left ↔ z ∈ g.leftTube.domain := by
  refine ⟨fun h => ?_, fun h => ⟨_, g.left_emb h⟩⟩
  apply g.leftTube_dom.mpr
  rcases le_total z.1 0 with h' | h'
  · exact ⟨hz,h'⟩
  have : g.tube z ∈ g.tube.seam := by
    rw [← g.inter]
    exact ⟨h, ⟨_, g.right_emb (g.rightTube_dom.mpr ⟨hz,h'⟩)⟩⟩
  exact ⟨hz, ((g.tube.embedding_mem_seam hz).mp this).le⟩

lemma tube_mem_right {z} (hz : z ∈ g.tube.domain) :
    g.tube z ∈ range g.right ↔ z ∈ g.rightTube.domain := by
  refine ⟨fun h => ?_, fun h => ⟨_, g.right_emb h⟩⟩
  apply g.rightTube_dom.mpr
  rcases le_total 0 z.1 with h' | h'
  · exact ⟨hz,h'⟩
  have : g.tube z ∈ g.tube.seam := by
    rw [← g.inter]
    exact ⟨⟨_, g.left_emb (g.leftTube_dom.mpr ⟨hz,h'⟩)⟩, h⟩
  exact ⟨hz, ((g.tube.embedding_mem_seam hz).mp this).ge⟩

lemma left_mem_tube {a} : g.left a ∈ g.tube.range ↔ a ∈ g.leftTube.range := by
  constructor
  · rintro ⟨z,hz,h⟩
    have hz' := (g.tube_mem_left hz).mp ⟨a,h.symm⟩
    exact ⟨_,hz',g.left_inj ((g.left_emb hz').trans h)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(g.leftTube_dom.mp hz).1,(g.left_emb hz).symm⟩

lemma right_mem_tube {b} : g.right b ∈ g.tube.range ↔ b ∈ g.rightTube.range := by
  constructor
  · rintro ⟨z,hz,h⟩
    have hz' := (g.tube_mem_right hz).mp ⟨b,h.symm⟩
    exact ⟨_,hz',g.right_inj ((g.right_emb hz').trans h)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(g.rightTube_dom.mp hz).1,(g.right_emb hz).symm⟩

lemma inv_left {a} (ha : a ∈ g.leftTube.range) :
    g.tube.inv (g.left a) = g.leftTube.inv a := by
  rcases ha with ⟨z,hz,rfl⟩
  rw [g.left_emb hz, g.leftTube.inv_embedding hz, g.tube.inv_embedding (g.leftTube_dom.mp hz).1]

lemma inv_right {b} (hb : b ∈ g.rightTube.range) :
    g.tube.inv (g.right b) = g.rightTube.inv b := by
  rcases hb with ⟨z,hz,rfl⟩
  rw [g.right_emb hz, g.rightTube.inv_embedding hz, g.tube.inv_embedding (g.rightTube_dom.mp hz).1]

lemma left_leftInv {x} (hx : x ∈ range g.left) : g.left (g.leftInv x) = x := by
  rcases hx with ⟨a,rfl⟩
  rw [g.left_inv]

lemma right_rightInv {x} (hx : x ∈ range g.right) : g.right (g.rightInv x) = x := by
  rcases hx with ⟨b,rfl⟩
  rw [g.right_inv]

variable {Z : Sort*}

open Classical in
/-- Paste fields across the seam. -/
def join (p : A → Z) (q : B → Z) (x : X) : Z :=
  if x ∈ range g.left then p (g.leftInv x) else q (g.rightInv x)

lemma join_left (p : A → Z) (q : B → Z) (a : A) :
    g.join p q (g.left a) = p a := by
  rw [join, ite_eq_left (mem_range_self a), g.left_inv]

lemma join_right {p : A → Z} {q : B → Z}
    (h : ∀ y, p (g.leftTube.centralSlice y) = q (g.rightTube.centralSlice y)) (b : B) :
    g.join p q (g.right b) = q b := by
  by_cases hb : g.right b ∈ range g.left
  · rcases g.right_mem_left.mp hb with ⟨y,rfl⟩
    rw [g.right_mid, ← g.left_mid, g.join_left, h]
  rw [join, ite_eq_right hb, g.right_inv]

lemma ext_fn {f f' : X → Z} (hl : ∀ a, f (g.left a) = f' (g.left a))
    (hr : ∀ b, f (g.right b) = f' (g.right b)) : f = f' := by
  funext x
  rcases g.cases x with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact hl _
  · exact hr _

end Glue

end Yamabe.Manifolds

end

end

end OAI
