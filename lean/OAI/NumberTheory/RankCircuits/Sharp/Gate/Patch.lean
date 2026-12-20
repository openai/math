module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Simplex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Resolution Stage Real Filter

variable {K : Type} [Field K] {Ω : Type} {r : Resolution}

/-- Approximate rate shares for one patch. -/
abbrev Share := { v // Interior v }

/-- A child signal for each slot, depending on the share triple. -/
abbrev Children (α : Type*) := Share → Trio α

/-- Leave almost-zero-share slots unchanged. -/
def Spare (p : ℝ) {α : Type*} (v : α) (x : Children α) :=
  ∀ (s : Share) (j), s.val j ≤ exp (-p) → x s j = v

/-- A patch. -/
structure Patch (K Ω : Type) [Field K] (r : Resolution) where
  tile : r.Tile K Ω
  box : r.Pair
  share : Share
  near u : tile.t.Compatible box u → ∀ j, |u j - share.val j| ≤ exp (-r.p)

namespace Patch

variable (a : Patch K Ω r)

abbrev post := a.tile.t.post a.box

def value (w : Watch K Ω) (n : ℕ) (p : w.R.Point) (Z : Trio (Ω → K)) :=
  a.post.act _ (w.tri n p Z)

/-- Replacement of tile inputs for the given children. -/
structure Replaces (w : Watch K Ω) (x : Children (Ω → K)) (Z : Trio (Ω → K)) : Prop where
  read j : w.Reads (a.tile.cut j) (x a.share j) (Z j)
  spare j : a.share.val j ≤ exp (-r.p) → Z j = a.tile.x j

variable {a : Patch K Ω r} {w : Watch K Ω}
    {x y : Children (Ω → K)} {Z Z' : Trio (Ω → K)}

lemma reference {v} (h : a.tile.Sound w v) :
    a.Replaces w (fun _ _ => v) a.tile.x :=
  ⟨h.read, fun _ _ => rfl⟩

lemma Replaces.fits (h : a.Replaces w x Z) : a.tile.t.Fits w Z :=
  Tile.fits h.read

variable (n : ℕ) (p : w.R.Point)

lemma triple (a : Patch K Ω r) (Z) :
    w.R.Triple (fun i => a.post.act _ (tri n p (diced i (w.triple Z))))
      (a.value w n p Z) :=
  (tri.triple ..).map a.post.lin.tot

lemma Replaces.ink (h : a.Replaces w x Z) (h' : a.Replaces w y Z') {c : w.R.Hue}
    (like : ∀ s j, c.Like (w.e (x s j)) (w.e (y s j))) :
    c.ink (a.value w n p Z - a.value w n p Z') := by
  refine ((a.triple n p Z).sub (a.triple n p Z')).port (fun i => ?_)
  by_cases bad : ¬ ∃ u, a.tile.t.Compatible a.box u ∧ ∀ j, w.R.At (i j) (u j * p.r)
  · have z := not_ne_iff.mp (mt (h.fits.compatible n p) bad)
    have z' := not_ne_iff.mp (mt (h'.fits.compatible n p) bad)
    rw [z,z',sub_self]; exact c.ink.zero
  obtain ⟨u,hu,hi⟩ := not_not.mp bad
  rw [← map_sub]
  apply a.post.port c.all
  apply tri.ink
  intro j
  rcases (hu.nonneg j).eq_or_lt with z|pos
  · have e : a.share.val j ≤ exp (-r.p) := by cash [a.near u hu j]
    simp only [diced,Watch.triple,h.spare j e,h'.spare j e,sub_self]
    exact c.ink.zero
  · let q : w.R.Point := ⟨i j, _, mul_pos pos p.pos, hi j⟩
    change c.ink (q.e (w.e (Z j)) - q.e (w.e (Z' j)))
    rw [h.read j q,h'.read j q, ← map_sub]
    exact (a.tile.cut j).port c.all ((like _ _).dif q)

end Patch

/-- Tracking hypotheses at children for one output point p.
We must choose counts totaling `k`, never allocating to potentially
zero shares; and at the resulting positive rates the children must
be tracked for those counts. -/
def Funded (prec : ℝ) (w : Watch K Ω) (T : w.R.Track) (x : Children (Ω → K))
    (p : w.R.Point) (k : ℕ) :=
  ∀ s : Share, ∃ m : Trio ℕ, m.total = k ∧
    (∀ j, s.val j ≤ exp (-prec) → m j = 0) ∧
    ∀ (j) (q : w.R.Point), |q.r / p.r - s.val j| ≤ exp (-prec) →
      T.port (m j) q.r (q.e (w.e (x s j)))

lemma Patch.Replaces.track {a : Patch K Ω r} {w : Watch K Ω}
    {x : Children (Ω → K)} {Z} {T : w.R.Track} {p : w.R.Point} {k} (n : ℕ)
    (h : a.Replaces w x Z) (hx : Funded r.p w T x p k) :
    T.port k p.r (a.value w n p Z) := by
  obtain ⟨m,mk,small,paid⟩ := hx a.share
  refine (a.triple n p Z).port (fun i => ?_)
  by_cases zero : a.post.act _ (tri n p (diced i (w.triple Z))) = 0
  · rw [zero]; exact Port.zero _
  obtain ⟨u,hu,hi⟩ := h.fits.compatible n p zero
  apply a.post.port (T.all _ _)
  let d : Trio ℝ := fun j => u j * p.r
  have e : d.total = p.r := by cash [hu.total] unfold [Trio.total,d]
  rw [← mk, ← e]
  apply tri.track
  intro j
  rcases (hu.nonneg j).eq_or_lt with z|pos
  · rw [small j (by cash [a.near u hu j]), show d j = 0 by cash unfold [d]]
    exact T.free _
  · let q : w.R.Point := ⟨i j, _, mul_pos pos p.pos, hi j⟩
    have g : q.r / p.r = u j := mul_div_cancel_right₀ _ p.pos.ne'
    change T.port (m j) q.r (q.e (w.e (Z j)))
    rw [h.read j q]
    exact (a.tile.cut j).port (T.all _ _) (paid j q (by rw [g]; exact a.near u hu j))

namespace Resolution

abbrev Pages (r : Resolution) := r.Index × r.Pair

lemma pages_size : Fintype.card r.Pages ≤ exp (10^12*r.p) := by
  rw [Fintype.card_prod]
  lcash [r.big,r.index_size,r.pair_size]

abbrev Folio (r : Resolution) (K Ω : Type) [Field K] :=
  r.Pages → Patch K Ω r

namespace Folio

/-- Decomposition of v over the folio, on original tile inputs. -/
structure Sound (f : r.Folio K Ω) (w : Watch K Ω) (v : Ω → K) : Prop where
  sound i : (f i).tile.Sound w v
  decomp n (p : w.R.Point) : p.e (w.e v) = ((-2 : K)⁻¹) •
    ∑ i, (f i).value w n p (f i).tile.x

/-- Spectral evaluation of a replacement. -/
def Eval (f : r.Folio K Ω) (w : Watch K Ω) (x : Children (Ω → K)) (v : Ω → K) :=
  ∃ Z : _ → _, (∀ i, (f i).Replaces w x (Z i)) ∧
    ∀ᶠ n in atTop, ∀ p : w.R.Point, p.e (w.e v) = ((-2 : K)⁻¹) •
      ∑ i, (f i).value w n p (Z i)

variable {f : r.Folio K Ω} {w : Watch K Ω} {x y : Children (Ω → K)} {u v : Ω → K}

lemma Sound.eval (h : f.Sound w v) : f.Eval w (fun _ _ => v) v :=
  ⟨_, fun i => Patch.reference (h.sound i), Eventually.of_forall h.decomp⟩

lemma Eval.like (h : f.Eval w x u) (h' : f.Eval w y v) {c : w.R.Hue}
    (g : ∀ s j, c.Like (w.e (x s j)) (w.e (y s j))) :
    c.Like (w.e u) (w.e v) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,e'⟩ := h'
  obtain ⟨n,hn,hn'⟩ := (e.and e').exists
  intro p
  rw [map_sub,hn p,hn' p, ← smul_sub, ← Finset.sum_sub_distrib]
  exact c.ideal.scalar (c.ink.sum fun i _ => (a i).ink n p (b i) g) _

lemma Eval.track (h : f.Eval w x u) {T : w.R.Track} {p : w.R.Point} {k}
    (hx : Funded r.p w T x p k) :
    T.port k p.r (p.e (w.e u)) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨n,hn⟩ := e.exists
  rw [hn p]
  exact T.scalar _ _ (Port.sum _ (fun i _ => (a i).track n hx)) _

end Folio
end Resolution

/-- A ±1 signal. -/
def Sign (x : Ω → K) := ∀ i, x i = 1 ∨ x i = -1

lemma Sign.int {x : Ω → K} (h : Sign x) : Integer 0 x := by
  intro i
  rcases h i with a|a
  · exact ⟨1,by simp [a],by simp⟩
  · exact ⟨-1,by simp [a],by simp⟩

lemma Sign.sq {x : Ω → K} (h : Sign x) : x*x = 1 := by
  funext i
  rcases h i with a|a <;> simp [a]

/-- Purchase of a reference folio for a sign signal. -/
theorem Game.folio [CharZero K] (G : Game K) [G.Live] (r : Resolution)
    {v : G.Signal} (hv : Sign v) :
    G.Get (r.p+1) (fun U => ∃ f : r.Folio K G.Ω, ∀ w ∈ U, f.Sound w v) := by
  refine (decompose G r (hv.int.mono (by cash [r.big]))).map ?_
  rintro U ⟨e,total,h⟩
  choose u hu g using fun i b => (e i).t.anchor b
  let f : r.Folio K G.Ω :=
    fun (i,b) => ⟨e i,b,⟨u i b,hu i b⟩,g i b⟩
  refine ⟨f, fun w hw => ⟨fun _ => h w hw _,fun n p => ?_⟩⟩
  have sum i : ∑ b, (f (i,b)).value w n p (f (i,b)).tile.x = w.tri n p (e i).x :=
    (h w hw i).fits.sum n p
  have sq : w.e v * w.e v = 1 := by rw [← map_mul,hv.sq,map_one]
  have tri : w.tri n p (fun _ => v) = (-2 : K) • p.e (w.e v) :=
    Stage.tri.sign n p (w.pos v) sq
  rw [Fintype.sum_prod_type]
  simp_rw [sum]
  rw [total w n p,tri,inv_smul_smul₀ (by norm_num : (-2 : K) ≠ 0)]

end OAI.NumberTheory.RankCircuits.Sharp
