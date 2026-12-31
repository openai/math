module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Move

/-!
# Local collapses of rows

To merge rows I, we use a *system* of algebra automorphisms. Each
automorphism is responsible for a finite set of the rows, merging
them to a spare destination row j of a particular wire. It implements
a local replacement with inverse controllable. We require the system
equivariant for moving the spare destination and other spectator rows
(any row placements fixing I).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open Cardinal
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {M : Type} {m : M → Model k P}

/-- Spare destination row. -/
@[ext] structure Socket (I : Set P.I) (w : W) where
  row : P.I
  wire : P.wire row = w
  fresh : row ∉ I

variable {I : Set P.I} {w : W}

namespace Socket

variable (j : Socket I w)

def hit (k : P.I) : P.I := if k ∈ I then j.row else k

def image (s : Finset P.I) : Finset P.I := s.image j.hit

theorem image_off {s} (h : ∀ k ∈ s, k ∉ I) : j.image s = s := by
  rw [image, Finset.image_congr (g := id) (by intro k hk; simp [hit,h k hk]), Finset.image_id]

theorem mem_image {s k} (h : k ∈ s) : j.hit k ∈ j.image s :=
  Finset.mem_image.mpr ⟨_,h,rfl⟩

theorem outside {s k} (h : k ∈ j.image s) : k ∉ I := by
  obtain ⟨l,-,rfl⟩ := Finset.mem_image.mp h
  rw [hit]
  split
  · exact j.fresh
  · assumption


theorem image_move (p : P.Move) (hp : ∀ i ∈ I, p i = i)
    {j' : Socket I w} (he : p j.row = j'.row) (s) :
    j'.image (s.map p.emb) = (j.image s).map p.emb := by
  simp only [image, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro i _
  change j'.hit (p i) = p (j.hit i)
  by_cases h : i ∈ I
  · rw [hp i h]; simp [hit,h,he]
  · have o : p i ∉ I := fun t => h ((p.injective (hp _ t)) ▸ t)
    simp [hit,h,o]

end Socket

structure Collapse (I : Set P.I) (w : W) (d : Model k P) where
  atWord (j : Socket I w) (s : Finset P.I) : d.R ≃ₐ[k] d.R
  coh (j) {t x} (hx : x ∈ d.onWord t) (ht : j.row ∉ t)
    (s) (h : ∀ i ∈ t, i ∈ I → i ∈ s) : atWord j s x = atWord j t x
  supp (j) {s x} (hx : x ∈ d.onWord s) (hs : j.row ∉ s) :
    atWord j s x ∈ d.onWord (j.image s)
  away (j) {s x} (hx : x ∈ d.onWord s) (hs : j.row ∉ s) (off : ∀ i ∈ s, i ∉ I) :
    atWord j s x = x
  back (j) {t x} (hx : x ∈ d.onWord t) (s) (ht : j.row ∈ t) :
    (atWord j s).symm x ∈ d.onWord (s ∪ t)
  move (p : P.Move) (hp : ∀ i ∈ I, p i = i) (j j' : Socket I w)
    (h : p j.row = j'.row) (s x) :
    d.move p (atWord j s x) = atWord j' (s.map p.emb) (d.move p x)

namespace Collapse

variable {d : Model k P} (c : Collapse I w d) (j : Socket I w)

theorem enlarge {t x} (hx : x ∈ d.onWord t) (ht : j.row ∉ t)
    {s} (h : t ⊆ s) : c.atWord j s x = c.atWord j t x :=
  c.coh j hx ht _ (fun _ m _ => h m)

theorem commute {t s x y} (hx : x ∈ d.onWord t) (ht : j.row ∉ t)
    (hy : y ∈ d.onWord s) (hs : j.row ∉ s) (comm : Commute x y) :
    Commute (c.atWord j t x) (c.atWord j s y) := by
  have h := comm.map (c.atWord j (t ∪ s))
  rwa [c.enlarge j hx ht Finset.subset_union_left,
    c.enlarge j hy hs Finset.subset_union_right] at h

variable (p : P.Move) (hp : ∀ i, p i ≠ j.row)

theorem notMem_map (s : Finset P.I) (hp : ∀ i, p i ≠ j.row) : j.row ∉ s.map p.emb := by
  rintro h
  obtain ⟨i,-,e⟩ := Finset.mem_map.mp h
  exact hp i e

def act (x : d.R) : d.R :=
  c.atWord j ((d.cover x).choose.map p.emb) (d.move p x)

include hp in
private theorem act_eq {s x} (hx : x ∈ d.onWord s) :
    c.act j p x = c.atWord j (s.map p.emb) (d.move p x) := by
  let t := (d.cover x).choose
  have xt : x ∈ d.onWord t := (d.cover x).choose_spec
  exact (c.enlarge j (d.move_mem p xt) (notMem_map j p _ hp) Finset.subset_union_left).symm.trans
    (c.enlarge j (d.move_mem p hx) (notMem_map j p _ hp) Finset.subset_union_right)

private theorem together (x y : d.R) : ∃ s, x ∈ d.onWord s ∧ y ∈ d.onWord s :=
  (d.cover x).elim fun _ hx => (d.cover y).elim fun _ hy =>
    ⟨_, d.mono Finset.subset_union_left hx, d.mono Finset.subset_union_right hy⟩

/-- Total operator action: place away from socket, then collapse. -/
def total (hp : ∀ i, p i ≠ j.row) : d.R →ₐ[k] d.R where
  toFun := c.act j p
  map_zero' := by simp [act]
  map_one' := by simp [act]
  commutes' x := by simp [act]
  map_mul' x y := by
    obtain ⟨s,hx,hy⟩ := together x y
    rw [c.act_eq j p hp ((d.onWord s).mul_mem hx hy), c.act_eq j p hp hx, c.act_eq j p hp hy,
      map_mul,map_mul]
  map_add' x y := by
    obtain ⟨s,hx,hy⟩ := together x y
    rw [c.act_eq j p hp ((d.onWord s).add_mem hx hy), c.act_eq j p hp hx, c.act_eq j p hp hy,
      map_add,map_add]

theorem total_eq {s x} (hx : x ∈ d.onWord s) :
    c.total j p hp x = c.atWord j (s.map p.emb) (d.move p x) := c.act_eq j p hp hx

theorem total_injective : Function.Injective (c.total j p hp) := by
  intro x y h
  obtain ⟨_,hx,hy⟩ := together x y
  rw [c.total_eq j p hp hx, c.total_eq j p hp hy] at h
  exact d.move_injective _ ((c.atWord j _).injective h)

theorem image_eq (s : Finset P.I) : s.image (j.hit ∘ p) = j.image (s.map p.emb) := by
  rw [Socket.image, Finset.map_eq_image, Finset.image_image]
  rfl

theorem total_supp {s x} (hx : x ∈ d.onWord s) :
    c.total j p hp x ∈ d.onWord (s.image (j.hit ∘ p)) := by
  rw [c.total_eq j p hp hx,image_eq]
  exact c.supp j (d.move_mem p hx) (notMem_map j p _ hp)

theorem total_away {s x} (hx : x ∈ d.onWord s) (off : ∀ i ∈ s, p i ∉ I) :
    c.total j p hp x = d.move p x := by
  rw [c.total_eq j p hp hx]
  apply c.away j (d.move_mem p hx) (notMem_map j p _ hp)
  intro l hl
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hl
  exact off i hi
