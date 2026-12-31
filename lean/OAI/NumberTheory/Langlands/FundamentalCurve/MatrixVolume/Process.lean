module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process.Corps

/-!
# Synchronized critical clips, all packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process

open Matrix Filter

variable {d : ℕ} {ι : Type} {A : StarSubalgebra ℝ (Mat d)}
  {T : Sq d ι} {b : ι → Bool} {N : ℕ} {m : ℕ}

/-- Target positions retained while paying position q i. -/
def Through (q : Fin m ↪ ι) (i : Fin m) := KeptBy q i

open Classical in
noncomputable instance throughFinite [Fintype ι] (q : Fin m ↪ ι) (i : Fin m) :
    Fintype (Through q i) :=
  Subtype.fintype _

def cut (q : Fin m ↪ ι) (i : Fin m) : Through q i ↪ ι :=
  ⟨fun x => x.1, fun _ _ h => Subtype.ext h⟩

def head (q : Fin m ↪ ι) (i : Fin m) : Through q i :=
  ⟨q i, fun _ h => (q.injective h.symm).le⟩

namespace Corps
variable (G : Corps A T b N)

def Batch (q : Fin m ↪ ι) {n k} (f : Fin m × Fin k ↪ G.Fringe n) : Prop :=
  ∀ i x, G.Hits (q i) x ↔ ∃ j, f (i,j) = x

def Pays (V : Volume d) (a : ℝ) (q : Fin m ↪ ι) (r : Sq d Unit) (η : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    ∀ {k} (f : Fin m × Fin k ↪ G.Fringe n), G.Batch q f →
      due V a (G.field a n) (flattened f) (wage a r m k) ≤ η * factor a G.core

def Short (V : Volume d) (a ε : ℝ) [Fintype ι] (n : ℕ) : Prop :=
  ∀ (i : ι) (k : ℕ) (e : Fin k ↪ G.Fringe n),
    (∀ x, x ∈ Set.range e ↔ G.Hits i x) →
    ∀ j, k * V.v (shorten a (G.field a n) e j (pivot T i)) ≤ ε * factor a G.core

variable [Fintype ι] {V : Volume d} {a ε : ℝ}

lemma range_past_cut {q : Fin m ↪ ι} {n k} {f : Fin m × Fin k ↪ G.Fringe n}
    (hf : G.Batch q f) (i x) :
    x ∈ Set.range (G.past (cut q i) n) ↔ present f i x := by
  rw [G.range_past]
  constructor
  · intro h i' j he
    obtain ⟨y,hy⟩ := h _ ((hf i' x).mpr ⟨j,he.symm⟩)
    exact y.2 _ hy
  · intro h z hz
    refine ⟨⟨z, ?_⟩,rfl⟩
    rintro i' rfl
    obtain ⟨j,hj⟩ := (hf i' x).mp hz
    exact h i' j hj.symm

lemma charge (l : Laws A a V) {q : Fin m ↪ ι} {n k} {f : Fin m × Fin k ↪ G.Fringe n}
    (hf : G.Batch q f) (i) (j) {r : Sq d Unit}
    (hr : pivot (T.submatrix (cut q i) (cut q i)) (head q i) = r)
    (hs : (G.slice (cut q i)).Short V a ε n) :
    k * V.v (clip a (G.field a n) (flattened f) (finProdFinEquiv (i,j))
      (exitLength a r k j)) ≤ ε * factor a G.core := by
  have h := G.range_past_cut hf i
  obtain ⟨e,he⟩ := packet _ _ _ h
  have hh (x) : x ∈ Set.range e ↔ (G.slice (cut q i)).Hits (head q i) x := by
    rw [← G.hits_past]
    change _ ↔ G.Hits (q i) _
    rw [hf]
    exact exists_congr fun j => by rw [← he j, (G.past (cut q i) n).injective.eq_iff]
  rw [clip_packet h l he j (G.herm_field a n), G.past_field, ← hr]
  exact hs (head q i) k e hh j

end Corps

variable [Fintype ι] {V : Volume d} {a : ℝ}

lemma short (hV : Mixed A a V) (b : ι → Bool) (h : Herm A T) (hp : Pos T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ G : Corps A T b N,
      (|V.mix a G.p G.D / factor a G.core - factor a T| ≤ ε) ∧
      ∀ᶠ n in atTop, G.Short V a ε n := by
  filter_upwards [hV.twoTier b h hp hε] with N hN G
  exact hN G.u G.v G.bij G.pu G.pv G.herm G.pos G.target

/-- Two-tier estimate, paying all packets in order. It suffices to know
the pivot at the currently paid position after dropping already paid
(higher-numbered) packets, and that it's fixed independent of position. -/
lemma process (l : Laws A a V) (hV : Mixed A a V)
    (b : ι → Bool) (h : Herm A T) (hp : Pos T)
    (q : Fin m ↪ ι) {r : Sq d Unit} (hr : Pos r)
    (hpit : ∀ i, pivot (T.submatrix (cut q i) (cut q i)) (head q i) = r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ G : Corps A T b N,
      (|V.mix a G.p G.D / factor a G.core - factor a T| ≤ η) ∧
      G.Pays V a q r η := by
  obtain ⟨ε,hε,_,hscale⟩ := scale V a hr m hη
  filter_upwards [short hV b h hp hη, eventually_all.mpr fun i =>
    short hV (b ∘ cut q i) (h.submatrix (cut q i)) (hp.submatrix (cut q i).injective) hε]
    with N hm hs G
  refine ⟨(hm G).1, ?_⟩
  unfold Corps.Pays
  filter_upwards [eventually_all.mpr fun i => (hs i (G.slice (cut q i))).2] with n hn k f hf
  apply hscale (G.pos.factor_pos a).le
  intro j
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [wage_packet]
  exact G.charge l hf i j (hpit i) (hn i)

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process
