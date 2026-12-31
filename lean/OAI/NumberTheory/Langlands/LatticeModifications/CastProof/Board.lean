module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Comb.Knob

/-!
# Coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open _root_.CategoryTheory AG Space Fix Comb _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {X Y : Space k}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ} {u v : List (Step n E)} {s : Step n E}
  {f : Y ⟶ X}

structure Board (a : X ⟶ torus p k n E) (D F : E → Fin n → ℤ) (u v : List (Step n E))
    (f : Y ⟶ X) where
  c {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) : Chain p u A
  d {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) : Chain p v A
  cmap {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (y : Y A) :
    c (Y.map φ y) = (c y).baseChange φ.hom.toRingHom
  dmap {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (y : Y A) :
    d (Y.map φ y) = (d y).baseChange φ.hom.toRingHom
  csrc {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
    (c y).src = seed a D (f.app y)
  dsrc {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
    (d y).src = seed a F (f.app y)
  tgt {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) : (c y).tgt = (d y).tgt
  inj {A : CommAlgCat.{0} k} [PerfectRing A p] {y y' : Y A} :
    f.app y = f.app y' → c y = c y' → d y = d y' → y = y'
  surj {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (l : Chain p u A) (r : Chain p v A) :
    l.src = seed a D x → r.src = seed a F x → l.tgt = r.tgt →
    ∃ y, f.app y = x ∧ c y = l ∧ d y = r

def Board.swap (b : Board a D F u v f) : Board a F D v u f where
  c := b.d
  d := b.c
  cmap := b.dmap
  dmap := b.cmap
  csrc := b.dsrc
  dsrc := b.csrc
  tgt y := (b.tgt y).symm
  inj hx hc hd := b.inj hx hd hc
  surj x l r hl hr he := by
    obtain ⟨y, hy, hy₁, hy₂⟩ := b.surj x r l hr hl he.symm
    exact ⟨y, hy, hy₂, hy₁⟩

namespace Board

variable (b : Board a D F ([s] ++ u) v f)

abbrev lead (y : Y A) : Chain p [s] A := (b.c y).left
abbrev tail (y : Y A) : Chain p u A := (b.c y).right

omit [Finite E] in
lemma tail_map (φ : A ⟶ B) (y) :
    b.tail (Y.map φ y) = (b.tail y).baseChange φ.hom.toRingHom := by
  rw [tail, b.cmap]
  rfl

lemma float [PerfectLocal p Y] :
    ∃ q : Y ⟶ door a D s, q ≫ Grass.π .. = f ∧
      ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (y : Y A), Opens (q.app y) (b.lead y) := by
  have h {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (y) :
      (b.lead (Y.map φ y)).pt = (chain p k [s]).map φ (b.lead y).pt := by
    rw [lead, b.cmap φ y, ← Chain.pt_baseChange]
    rfl
  let m := PerfectLocal.lift p (fun y => (b.lead y).pt) h
  have e : m ≫ chain.src .. = f ≫ start a D := PerfectLocal.hom_ext p (by
    intro A _ y
    simp only [m, comp_app, PerfectLocal.lift_app]
    exact (congrArg Lats.pt (b.csrc y)).trans (seed_pt ..))
  obtain ⟨q, hq, e⟩ := (Grass.isPullback (start a D) (latSpace.red p k n s.factor) s.grRank).exists_lift
    (m ≫ chain.panel ..) f e
  refine ⟨q, e, fun A _ y => ?_⟩
  have h' := congrArg (fun q => q.app y) hq.symm
  simp only [comp_app, m, PerfectLocal.lift_app] at h'
  exact h'

end Board

variable {Z T : Space k} {D' : E → Fin n → ℤ}

structure Sail (D' F : E → Fin n → ℤ) (w : T ⟶ door a D s) where
  c {A : CommAlgCat.{0} k} [PerfectRing A p] (x : T A) : Chain p [s] A
  op {A : CommAlgCat.{0} k} [PerfectRing A p] (x : T A) : Opens (w.app x) (c x)
  g {A : CommAlgCat.{0} k} [PerfectRing A p] (x : T A) : Gauge n E (Ghost p A)
  gmap {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : T A) :
    g (T.map φ x) = Gauge.map (Ghost.map φ.hom.toRingHom) (g x)
  reset {A : CommAlgCat.{0} k} [PerfectRing A p] (x : T A) :
    Lats.gauge (g x) (c x).tgt = seed a D' (w.app x).base
  keep {A : CommAlgCat.{0} k} [PerfectRing A p] (x : T A) :
    Lats.gauge (g x) (seed a F (w.app x).base) = seed a F (w.app x).base

namespace Board

structure Fork (b : Board a D F ([s] ++ u) v f) (w : T ⟶ door a D s)
    (m : Z ⟶ Y) (l : Z ⟶ T) : Prop where
  fac : m ≫ f = l ≫ w ≫ Grass.π ..
  lead {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A) :
    Opens (w.app (l.app z)) (b.lead (m.app z))
  inj {A : CommAlgCat.{0} k} [PerfectRing A p] : Function.Injective (m.app : Z A → Y A)
  surj {A : CommAlgCat.{0} k} [PerfectRing A p] (x : T A) (y : Y A) :
    f.app y = (w.app x).base → Opens (w.app x) (b.lead y) → ∃ z, l.app z = x ∧ m.app z = y

namespace Fork
variable {b : Board a D F ([s] ++ u) v f}
  {w : T ⟶ door a D s} {m : Z ⟶ Y} {l : Z ⟶ T}
  (h : b.Fork w m l) (r : Sail D' F w)

include h
omit [PerfectRing A p] in
lemma start (z : Z A) : f.app (m.app z) = (w.app (l.app z)).base :=
  congrArg (fun q => q.app z) h.fac

lemma lead_eq (z : Z A) : b.lead (m.app z) = r.c (l.app z) :=
  (h.lead z).unique (r.op _)

lemma ext {z z' : Z A} (el : l.app z = l.app z')
    (ec : b.tail (m.app z) = b.tail (m.app z'))
    (ed : b.d (m.app z) = b.d (m.app z')) : z = z' := by
  apply h.inj
  refine b.inj (by rw [h.start, h.start, el]) ?_ ed
  have ea := (h.lead z).unique (el ▸ h.lead z' : Opens _ (b.lead (m.app z')))
  rw [← Path.append_left_right (b.c (m.app z)), ← Path.append_left_right (b.c (m.app z'))]
  congr 1

lemma join (x : T A) (c : Chain p u A) (d : Chain p v A) (g : Chain p [s] A)
    (hg : Opens (w.app x) g) (hc : g.tgt = c.src) (hd : d.src = seed a F (w.app x).base)
    (he : c.tgt = d.tgt) :
    ∃ z, l.app z = x ∧ b.tail (m.app z) = c ∧ b.d (m.app z) = d := by
  obtain ⟨y, ey, ec, ed⟩ := b.surj _ (g.append c hc) d hg.src hd he
  obtain ⟨z, el, rfl⟩ := h.surj x y ey (by rw [Board.lead, ec, Path.left_append]; exact hg)
  exact ⟨z, el, by rw [tail, ec, Path.right_append], ed⟩

omit h [Finite E] [PerfectRing k p] in
private lemma gi (g : Gauge n E (Ghost p A)) :
    Function.Injective (fun c : Chain p u A => Chain.gauge g c) :=
  Function.LeftInverse.injective (g := Chain.gauge (w := u) g⁻¹)
    (fun x => by simp [← Chain.gauge_mul])

def next : Board (w ≫ Grass.π .. ≫ a) D' F u v l where
  c z := Chain.gauge (r.g (l.app z)) (b.tail (m.app z))
  d z := Chain.gauge (r.g (l.app z)) (b.d (m.app z))
  cmap φ z := by rw [Chain.gauge_baseChange, m.naturality, l.naturality, b.tail_map, r.gmap]
  dmap φ z := by rw [Chain.gauge_baseChange, m.naturality, l.naturality, b.dmap, r.gmap]
  csrc z := by
    change Lats.gauge _ (b.lead (m.app z)).tgt = _
    rw [h.lead_eq r, r.reset]
    rfl
  dsrc z := by
    rw [Chain.gauge_src, b.dsrc, h.start, r.keep]
    rfl
  tgt z := congrArg (Lats.gauge _) (b.tgt _)
  inj el ec ed := by
    rw [el] at ec ed
    exact h.ext el (gi _ ec) (gi _ ed)
  surj x c d hc hd he := by
    have ec : c.src = Lats.gauge (r.g x) (r.c x).tgt :=
      hc.trans (r.reset x).symm
    have ed : d.src = Lats.gauge (r.g x) (seed a F (w.app x).base) :=
      hd.trans (r.keep x).symm
    obtain ⟨z, el, hz, hz'⟩ := h.join x (Chain.gauge (r.g x)⁻¹ c) (Chain.gauge (r.g x)⁻¹ d) _
      (r.op x) (by simp [ec, ← Lats.gauge_mul]) (by simp [ed, ← Lats.gauge_mul])
      (congrArg (Lats.gauge _) he)
    exact ⟨z, el, by simp [el, hz, ← Chain.gauge_mul], by simp [el, hz', ← Chain.gauge_mul]⟩

end Fork
end Board
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
