module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
import OAI.NumberTheory.Langlands.LatticeModifications.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Coil
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Two-slot pose coordinates

Fixing the inside offsets and the offset g between labels. Read through
either side using ordinariness. Pack a pair of strings in the common first
slot and an address d.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open Tags.String FieldSetup Scope

variable {n : Bower l a} {m : Mode n}

open Gale MGL Quake

variable {b : Banner l a} {v : n.nest.Spinner}
  {V : Venue l (fun _ => a)} {Z : Finset ℕ}
abbrev House (S : FieldSetup F) := AutoSpace S.n F
abbrev bend (d : House S) (g : Offset S.n F) := (Offset.adel g)⁻¹ • d

structure Canvas (b : Banner l a) (V : Venue l (fun _ => a)) (Z : Finset ℕ) : Prop where
  ordinary : a.Ordinary
  ne : b.x ≠ b.z
  slots : Z = {b.x,b.z}
  same : b.Same V

namespace Canvas

abbrev pairShift (l : S.Scope p) (j : l.J) (d : House S) :=
  l.view d (1,j⁻¹,1)

variable (r : Canvas b V Z)

def X (r : Canvas b V Z) : Z := ⟨b.x, by rw [r.slots]; simp⟩
def Y (r : Canvas b V Z) : Z := ⟨b.z, by rw [r.slots]; simp⟩

lemma apart : r.X ≠ r.Y := fun h => r.ne (congr_arg Subtype.val h)
lemma which (k : Z) : k = r.X ∨ k = r.Y := by
  rcases k with ⟨k,h⟩
  have h := h
  rw [r.slots] at h
  rcases Finset.mem_insert.mp h with e|e
  · exact .inl (Subtype.ext e)
  · exact .inr (Subtype.ext (Finset.mem_singleton.mp e))

local notation "Q" => V.quake b.x

include r

lemma eye (k : Z) (s) : Quake.Same (V.quake k) s Q false := by
  refine ⟨?_, rfl, ?_⟩
  · cases s
    · rfl
    · exact r.ordinary.symm
  · rcases r.which k with rfl | rfl
    · rfl
    · exact r.same.symm

def scan (k : Z) (x : (V.quake k).Pair) : (V.quake b.x).String false :=
  (r.eye k false).equiv (x.string false)

lemma scan_id (k : Z) (x : (V.quake k).Pair) (s) :
    Ident (x.string s) (r.scan k x) :=
  (ordinary_pair r.ordinary x s false).trans ((r.eye k _).ident_equiv _)

lemma scan_side (k : Z) (x : (V.quake k).Pair) (s) :
    (r.eye k s).equiv (x.string s) = r.scan k x :=
  ((r.eye k s).ident_equiv _).unique (r.scan_id ..)

lemma scan_bound (k : Z) (x : (V.quake k).Pair) (s) (i) :
    (r.scan k x).Bounded i ↔ (x.string s).Bounded i := by
  unfold Bounded
  rw [← (r.scan_id k x s).tip]

lemma uniq (k : Z) (x y : (V.quake k).Pair) (h : x.label = y.label)
    (eq : r.scan k x = r.scan k y) : x = y := by
  refine Pair.ext (funext fun s => (r.eye k s).equiv.injective ?_) h
  rw [r.scan_side, r.scan_side, eq]

private lemma scan_surj (k : Z) (d) (x) :
    ∃ y : (V.quake k).Pair, y.label = d ∧ r.scan k y = x := by
  have ord := ordinary_complete (q := V.quake k) r.ordinary
  obtain ⟨x,rfl⟩ := (r.eye k false).equiv.surjective x
  obtain ⟨y,e⟩ := (ord false).surjective ⟨x,d⟩
  exact ⟨y,congr_arg Site.label e, congr_arg ((r.eye k false).equiv)
    (congr_arg Site.string e)⟩

structure Occupies (r : Canvas b V Z) (o : Badge → Offset S.n F) (g : Offset S.n F)
  (d : House S) (x y : (V.quake b.x).String false)
    (P : V.Pose Z) : Prop where
  offset : P.offset = o
  home : (P.pair r.X).label = d
  away : (P.pair r.Y).label = bend d g
  left : r.scan r.X (P.pair r.X) = x
  right : r.scan r.Y (P.pair r.Y) = y

section
variable (o : Badge → Offset S.n F) (g : Offset S.n F)
  (d : House S) (x y : (V.quake b.x).String false)

lemma fits : ∃ P, r.Occupies o g d x y P := by
  choose z hl hs using fun k => r.scan_surj k
    (if k = r.X then d else bend d g)
    (if k = r.X then x else y)
  exact ⟨⟨z,o⟩, rfl, by simpa using hl r.X, by simpa [r.apart.symm] using hl r.Y,
    by simpa using hs r.X, by simpa [r.apart.symm] using hs r.Y⟩

-- selection
noncomputable def paint := (r.fits o g d x y).choose

lemma fits_paint : r.Occupies o g d x y (r.paint o g d x y) :=
  (r.fits o g d x y).choose_spec

end

variable {o : Badge → Offset S.n F} {g : Offset S.n F}
  {d : House S} {x y : (V.quake b.x).String false} {P : V.Pose Z}

lemma unique (h : r.Occupies o g d x y P) :
    r.paint o g d x y = P := by
  have k := r.fits_paint o g d x y
  refine Venue.Pose.ext (funext fun i => ?_) (k.offset.trans h.offset.symm)
  rcases r.which i with rfl|rfl
  · exact r.uniq _ _ _ (k.home.trans h.home.symm) (k.left.trans h.left.symm)
  · exact r.uniq _ _ _ (k.away.trans h.away.symm) (k.right.trans h.right.symm)

lemma labels (o g d x y) (x' y') :
    (r.paint o g d x y).label = (r.paint o g d x' y').label := by
  have h := r.fits_paint o g d x y
  have k := r.fits_paint o g d x' y'
  funext i
  rcases r.which i with rfl|rfl
  · exact h.home.trans k.home.symm
  · exact h.away.trans k.away.symm

section
variable (l) [HaveLocale]
omit r

lemma slide (d) (g) :
    l.view d (g,1,1) = bend d g := by
  let := l.action
  exact l.geometry_OK.as_shift d g

lemma sight (d) (g j h) :
    l.view (bend d g) (1,j,h) = l.view d (g,j,h) := by
  let := l.action
  rw [← slide l]
  exact (l.geometry_OK.act ..).trans
    (congr_arg (l.view d) (by ext <;> simp))

lemma commute (d) (g j h) :
    l.view (bend d g) (1,j,h) = bend (l.view d (1,j,h)) g := by
  let := l.action
  rw [sight, ← slide l]
  exact ((l.geometry_OK.act ..).trans
    (congr_arg (l.view d) (by ext <;> simp))).symm

end

lemma window [HaveLocale] (o g d x y j h) (k) :
    (r.paint o g (l.view d (1,j,h)) (Quake.shift Q j⁻¹ x) (Quake.shift Q j⁻¹ y)).pair k =
      ((r.paint o g d x y).pair k).window (1,j,h) := by
  have u := r.fits_paint o g d x y
  have w := r.fits_paint o g (l.view d (1,j,h)) (Quake.shift Q j⁻¹ x) (Quake.shift Q j⁻¹ y)
  apply r.uniq k
  · change _ = l.view _ _
    rcases r.which k with rfl|rfl
    · rw [u.home, w.home]
    · rw [u.away, w.away, commute]
  · have mv (p : (V.quake k).Pair) :
        r.scan k (p.window (1,j,h)) = Quake.shift Q j⁻¹ (r.scan k p) :=
      (r.eye k false).shift j⁻¹ _
    rw [mv]
    rcases r.which k with rfl|rfl
    · rw [u.left,w.left]
    · rw [u.right,w.right]

lemma tilt [HaveLocale] (o g d x y j h) :
    (r.paint o g d x y).Tilt
      (r.paint o g (l.view d (1,j,h)) (Quake.shift Q j⁻¹ x) (Quake.shift Q j⁻¹ y))
      (fun _ => j) :=
  ⟨(r.fits_paint ..).offset.trans (r.fits_paint ..).offset.symm,
    fun _ => ⟨h,r.window ..⟩⟩

omit r in
private lemma window_mark [HaveLocale] {q : l.Quake} (p : q.Pair) (j) :
    p.window (1,j⁻¹,1) = p.remark j := by
  refine Pair.ext (funext fun s => ?_) ?_
  · exact congrArg (q.shift · (p.string s)) (inv_inv j)
  · let := l.action
    exact l.geometry_OK.as_smul p.label j⁻¹

lemma mark [HaveLocale] (o g d x y j) :
    r.paint o g (pairShift l j d) (Quake.shift Q j x) (Quake.shift Q j y) =
      (r.paint o g d x y).remark (fun _ => j) := by
  refine Venue.Pose.ext (funext fun k => ?_) ?_
  · have w := r.window o g d x y j⁻¹ 1 k
    rw [inv_inv, window_mark] at w
    exact w
  · exact (r.fits_paint ..).offset.trans (r.fits_paint ..).offset.symm

lemma tier {N} (o)
    (left : d ∈ S.levels N) (right : bend d g ∈ S.levels N)
    (hx : x.Bounded N) (hy : y.Bounded N) :
    (r.paint o g d x y).Tier N := by
  have h := r.fits_paint o g d x y
  intro k
  constructor
  · rcases r.which k with rfl | rfl
    · rwa [h.home]
    · rwa [h.away]
  · intro s
    rw [← r.scan_bound]
    rcases r.which k with rfl | rfl
    · rwa [h.left]
    · rwa [h.right]

lemma scan_left (P : V.Pose Z) :
    (P.pair r.X).string false = r.scan r.X (P.pair r.X) :=
  (r.scan_id r.X _ false).eq

omit r in
private lemma coupled {q r : l.Quake} {p : q.Pair} {u : r.Pair} {w t}
    (h : p.Link u w t g) {y} (e : Ident (u.string false) (y : q.String false)) :
    Seal w t (p.string false) y := by
  obtain ⟨-,rfl,h⟩ := h
  rw [← e.eq]
  exact h

lemma decompose {w t}
    (h : (P.pair r.X).Link (P.pair r.Y) w t g) :
    ∃ y, Seal w t ((P.pair r.X).string false) y ∧
      r.paint P.offset g (P.pair r.X).label ((P.pair r.X).string false) y = P :=
  ⟨_,coupled h (r.scan_id r.Y _ false),
    r.unique ⟨rfl,rfl,h.1,(r.scan_left P).symm,rfl⟩⟩

def Lights (p : Portico S) (c : b.Center V) (D : ℝ) (P : V.Pose Z) : Prop :=
  (∃ a ∈ c, P.pair r.X ∈ (p.left b.w).spot a D) ∧
  (∃ a ∈ b.centerZ V c, P.pair r.Y ∈ (p.right b.w).spot a D)

omit r in
private lemma second {s t : S.Timbre p} (e : s = t)
    {c : Option (Banner.Days l a s)} {u : (⟨a,t⟩ : l.Quake).Pair}
    {y₀ y : Banner.Days l a s} {D : ℝ} {bl : Blot S}
    (hy : y₀ ∈ c) (seal' : Seal bl.w D y₀ y)
    (same : Ident (u.string false) y)
    (label : u.label ∈ bl.trace) :
    ∃ a ∈ Banner.move e c, u ∈ bl.spot a D := by
  subst t
  rw [← same.eq] at seal'
  exact ⟨y₀,hy,seal',label⟩

lemma lights {p₀ : Portico S} {c : b.Center V} {y₀} {D}
    (o) (hy : y₀ ∈ c) {u} (hu : u ∈ p₀.U) (hg : u*g ∈ p₀.V)
    (sx : Seal b.w D y₀ x) (sy : Seal b.w D y₀ y) :
    r.Lights p₀ c D (r.paint o g (p₀.addr u) x y) := by
  have h := r.fits_paint o g (p₀.addr u) x y
  constructor
  · refine ⟨y₀,hy,?_,u,hu,h.home.symm⟩
    rw [r.scan_left, h.left]
    exact sx
  · rw [Banner.centerZ_eq b V r.same]
    refine second r.same hy sy ?_ ⟨u*g,hg, (p₀.addr_mul u g).trans h.away.symm⟩
    have q := r.scan_id r.Y ((r.paint o g (p₀.addr u) x y).pair r.Y) false
    rw [h.right] at q
    exact q

end Canvas
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
