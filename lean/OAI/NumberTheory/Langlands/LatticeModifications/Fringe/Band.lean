module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Strips
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Arch
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Still

/-!
# Still flag fibers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG

variable {p n d : ℕ} [Fact p.Prime]

section
variable {A : Type} [CommRing A] {L M P : Lat p n A}

/-- Strip fiber. -/
def Band (d : ℕ) (L M : Lat p n A) :=
  {w : Strip p n d A // w.v 0 = L ∧ w.v (Fin.last d) = M}

namespace Band

@[ext (iff := false)]
lemma ext {x y : Band d L M} (h : ∀ i, x.val.v i = y.val.v i) : x = y :=
  Subtype.ext (Ribbon.ext_v h)

def cons (a : Lat.Down 1 L P) (x : Band d P M) : Band (d+1) L M :=
  ⟨x.val.cons L (by rw [x.property.1]; exact a),rfl,
    (Ribbon.cons_last ..).trans x.property.2⟩

@[simp] lemma cons_zero (a : Lat.Down 1 L P) (x : Band d P M) :
    (cons a x).val.v 0 = L := rfl

@[simp] lemma cons_succ (a : Lat.Down 1 L P) (x : Band d P M) (i) :
    (cons a x).val.v i.succ = x.val.v i := by simp [cons]

lemma uncons (x : Band (d+1) L M) :
    ∃ (P : Lat p n A) (a : Lat.Down 1 L P) (y : Band d P M), cons a y = x := by
  obtain ⟨w,rfl,rfl⟩ := x
  exact ⟨_, w.step 0, ⟨w.tail,rfl,rfl⟩, Subtype.ext w.cons_tail⟩

lemma below (x : Band d L M) : M ≤ L := by
  obtain ⟨w,rfl,rfl⟩ := x
  exact w.anti_strip (Fin.zero_le _)

end Band
end

namespace Band

variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  {L M P Q H : Lat p n K}

lemma gap (x : Band d L M) : L.mass - M.mass = d := by
  obtain ⟨w,rfl,rfl⟩ := x
  exact w.gap

variable {k : Type} [CommRing k] [ZeroCast k p] [Algebra k K]
  (I : Interval (k := k) K) [PerfectRing I.A p]

abbrev Path (d : ℕ) (L M : Lat p n K) := Band d (L.map I.start) (M.map I.start)

def up (x : Band d L M) : Path I d L M :=
  ⟨x.val.base I.start, by simp [x.property.1,x.property.2]⟩

def read (x : Path I d L M) (t : K) : Band d L M :=
  ⟨x.val.base (I.stop t), by simp only [Ribbon.base_v, x.property.1, x.property.2,
    ibase_lat, and_self]⟩

omit [ZeroCast K p] [PerfectRing K p] in
@[simp] lemma up_v (x : Band d L M) (i) :
    (up I x).val.v i = (x.val.v i).map I.start := rfl

@[simp] lemma read_v (x : Path I d L M) (t) (i) :
    (read I x t).val.v i = (x.val.v i).map (I.stop t) := rfl

def Reads (h : Band d L M → K) : Prop :=
  ∀ x : Path I d L M, ∃ a, ∀ t, I.atK t a = h (read I x t)

lemma Reads.cons {h : Band (d+1) L M → K} (hr : Reads I h) (a : Lat.Down 1 L P) :
    Reads I (h ∘ Band.cons a) := by
  intro x
  obtain ⟨z,hz⟩ := hr (Band.cons (Lat.Down.map a I.start) x)
  refine ⟨z,fun t => (hz t).trans (congrArg h ?_)⟩
  apply Band.ext
  intro i
  cases i using Fin.cases <;> simp only [read_v, cons_zero, cons_succ, ibase_lat]

private lemma cross {h : Band (d+2) L M → K} (hr : Reads I h)
    (a : Lat.Down 1 L P) (b : Lat.Down 1 L Q)
    (u : Lat.Down 1 P H) (s : Lat.Down 1 Q H) (z : Band d H M)
    {v w} (bow : Bow L H v w) (hv : v ∈ P.sub) (hw : w ∈ Q.sub) :
    h (cons a (cons u z)) = h (cons b (cons s z)) := by
  obtain ⟨N,R,hN,dN,hR,dR,eN,eR,g⟩ := arch I bow u s hv hw
  obtain ⟨x,hx⟩ := hr (cons hN (cons dN (up I z)))
  obtain ⟨y,hy⟩ := hr (cons hR (cons dR (up I z)))
  have left : read I (cons hN (cons dN (up I z))) 0 = cons a (cons u z) := by
    refine Band.ext (Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))) <;>
      simp only [read_v, cons_zero, cons_succ, up_v, ibase_lat, eN]
  have right : read I (cons hR (cons dR (up I z))) 0 = cons b (cons s z) := by
    refine Band.ext (Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))) <;>
      simp only [read_v, cons_zero, cons_succ, up_v, ibase_lat, eR]
  rw [← left, ← right, ← hx, ← hy]
  apply I.rigid
  intro t ht
  rw [hx, hy]
  apply congrArg h
  refine Band.ext (Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))) <;>
    simp only [read_v, cons_zero, cons_succ, up_v, ibase_lat, g t ht]

theorem steady (d : ℕ) (L M : Lat p n K) :
    Steady I (read I : Path I d L M → K → Band d L M) := by
  induction d generalizing L with
  | zero =>
    intro h _ x y
    congr 1
    exact Band.ext (Fin.cases (x.property.1.trans y.property.1.symm) (fun i => Fin.elim0 i))
  | succ d ih =>
    intro h hr x y
    obtain ⟨P,a,x',rfl⟩ := uncons x
    obtain ⟨Q,b,y',rfl⟩ := uncons y
    have vary {T} (c : Lat.Down 1 L T) (z z' : Band d T M) :
        h (cons c z) = h (cons c z') :=
      ih T _ (Reads.cons I hr c) z z'
    by_cases hpq : P = Q
    · subst Q
      exact vary ..
    obtain ⟨u,s,v,hv,w,hw,bow⟩ := diamond a b hpq
    have hm := le_inf x'.below y'.below
    have gap := x'.gap
    have f := u.mass
    cases d with
    | zero => have := Lat.mass_mono hm; omega
    | succ d =>
      obtain ⟨z,hz⟩ := strip_exists (d := d) hm (by omega)
      exact (vary a x' (cons u ⟨z,hz⟩)).trans
        ((cross I hr a b u s _ bow hv hw).trans (vary b _ y'))

end Band

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
