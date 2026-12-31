module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence.CadenceCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence.CadenceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Whisper
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key.LowKey
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic

/-!
# Listening through cuts

* A phase-bounded sequence of arrows from the W-generators (a `Key`)
  gives a single arrow in localization. "Presents" means exactly a
  presentation in localization.
* By `positive_second`, the q-second masks have positive presentations
  in localization; thus they pass tests. They also have the sup formula
  with the raw q cut-sequence. So `Key.adjoin` recognizes actual
  cokernel triangles through the price cut.
* Spell out the cut and accounting consequences.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
open scoped Ac
open Oratorio Gauge Filter Topology

variable [Serre.Available.{0}] [BUP.Law] [ScopeAPI]
  {v : Venue} {s t : Format} (x : Player v s) (y : Player v t)
  {U : UFrame ℕ}

local notation "X" => over U x
local notation "G" => Gauge.one U

section
variable {a : seqs v.S} {r : ∀ n, Request x.base (a n)}
    {V : ∀ n, x.x.layout.Mask (a n)}

lemma presents {V' : (X).L.Mask a} (hv : ∀ i, Coords (V' i) (fun n => V n i))
    (k : Key (X) a) :
    Presents U x.x k.req V ↔ k.Presents V' := by
  constructor
  · intro h; exact ⟨(positive k).mp h.toPositive, fun i =>
      (k.ker i (hv i)).mpr ((tends ..).mpr (h.ker i))⟩
  · intro h; exact ⟨(positive k).mpr h.epi, fun i =>
      (tends ..).mp ((k.ker i (hv i)).mp (h.ker i))⟩

abbrev key (h : Presents U x.x r V) : Key (X) a :=
  ⟨⟨_,h.phases⟩,fun n => (r n).arrow⟩

lemma key_ok (h : Presents U x.x r V) :
    (key x h).Presents (fun i => packSb fun n => V n i) :=
  (presents x (fun _ => pack_coords _) _).mp h
end

lemma clear_result : Clear U x.x where
  unique {a _ _ _} h k _ χ c b := by
    have bound : Bound (X).P (fun _ => χ) _ := ⟨fun _ => c,fun _ => b⟩
    let A := Ac.piObj a
    obtain ⟨e,_⟩ := Seed.Presents.iso (X).grid_good (key_ok x (a := A) h) (key_ok x k)
    rw [← tends,bar_sub,sub_eq_zero]
    exact ((key x (a := A) h).tgt.value bound).symm.trans
      (((G).clear (X).P).reads bound (key x (a := A) k).tgt e.symm.untri)
  widen {a Y _ V q} b h := by
    let A := Ac.piObj a
    let k := key x (a := rep Y ⊗ₒ A) h
    let d : Key (X) (rep q.bat ⊗ₒ rep Y ⊗ₒ A) :=
      ⟨k.tgt,fun n => (x.insert _ _ b).hom ≫ₐ k.map n⟩
    have m : d.arrow = ((X).insert (rep q.bat) (rep Y ⊗ₒ A) (fun _ => b)).hom ≫ₐ k.arrow :=
      Air.arrow_seq _ ((X).root _) k.tgt _ _
    apply (presents x (fun i =>
      (pack_coords (fun n => V n i)).extendSecond (fun _ => q))
      (d.pre (tAssoc ..).hom)).mpr
    unfold Key.Presents
    erw [Key.pre_arrow,m]
    exact (X).good.change (tAssoc ..) ((X).amplify (fun _ => b) (key_ok x h))

lemma cutPhase {i} (a : (G).Air (X).P)
    (u : (X).scope.screen.Up i a.z)
    (d : (X).scope.screen.Down i a.z) :
    CutPhase U x.x a.1 i := by
  refine ⟨a.2,fun k j n => ?_⟩
  apply (tends ..).mp
  refine ((X).scope.compare k |>.cost_obs a j).symm.trans ?_
  apply ((G).cost_faithful _).eq_zero.mpr
  rcases n.lt_or_gt with n|n
  · exact d _ _ (by omega)
  · exact u _ _ (by omega)

lemma high {a} (k : Key (X) a) (p : k.Pos) (h : k.Cleared) :
    CutPhase U x.x (((X).root a).high k.tgt k.map).1 1 := by
  apply cutPhase x _ h.high
  let z := (X).root a
  have co := (X).sound.sees.co
  apply co.fib_down ((z.cone k.tgt k.map).cut (1/2)) _
    (fun i j n => h.low.down i j (by omega))
  choose d t using fun n => x.base.cat.coneObj_tri (k.map n).untri
  exact co.cone_down
    (z.tri k.tgt (z.cone k.tgt k.map) (fun n => (k.map n).untri) d (.of_forall t)).ext
    (Screen.Pos.down ((X).pos _)) (Screen.Pos.down p)

omit [Serre.Available.{0}] [BUP.Law] [ScopeAPI] in
lemma positive_part {a} (h : (G).bar a ≤ 0) :
    Tendsto (fun n => max 0 (a n)) U.f (𝓝 0) := by
  apply (tends ..).mp
  apply le_antisymm _ ((G).nonneg (fun _ => le_max_left ..))
  have p : ∀ z : ℝ, max 0 z ≤ z + |z| := by
    intro z
    exact max_le (by linarith [neg_le_abs z]) (by linarith [abs_nonneg z])
  apply ((G).le (fun n => p (a n))).trans
  rw [bar_add,bar_abs,abs_of_nonpos h]
  exact (add_neg_cancel ..).le

variable {g : Session x.x y.x} {Q : Batteries v.S}
    {ψ : y.base.cat → ℝ} (h : g.Good) (u : U.f ≤ atTop)
    {q : Program y.x.box}

local notation "P" => song x y h u

abbrev restrictCut (q : Program y.x.box) :
    Mor (rep q.cut.obj ⊗ₒ (P).reg) (rep q.wire ⊗ₒ (P).reg) :=
  (Ac.piMor (fun _ => q.cut.incl)) ▷ₐ (P).reg

lemma cutPost (py : Powered g.bank y.x ψ) (j : Speaks U g.swap Q ψ q)
    {k : Key (X) (rep q.wire ⊗ₒ (P).reg)}
    (t : k.Presents (wide x y h u q)) :
    k.Post (restrictCut x y h u q) (mask x y h u q) := by
  obtain ⟨_,r,_⟩ := h.swap.keeps py
  have p := positive_second x y h u (bounded U r) j
  apply k.adjoin _ t _ ((X).good.tests p)
  intro
  unfold restrictCut
  rw [← left_range,← right_range]
  rfl

include h u

lemma column (j) : ∃ r, Presents U x.x r (fun n => (g.pad n).col j) := by
  choose r p using fun n => (h.ok n).left j
  let k : Key (X) (rep (y.x.wire j) ⊗ₒ (P).reg) :=
    highKey r (fun n => (p n).pos)
  exact ⟨_,(presents x (fun i => (P).coords i j) k).mpr
    (k.presents (fun i => (P).coords i j) p (P).small)⟩

variable [QuantAPI]

theorem listener_result : Listener U g where
  column := column x y h u
  heard {Q ψ q r} enough py j i := by
    let k := key x (a := rep q.wire ⊗ₒ (P).reg) i
    have hk : k.Presents (wide x y h u q) :=
      (presents x (fun j => ((P).coords j t.box).extendSecond (fun _ => q)) k).mp i
    let c := k.pre (restrictCut x y h u q)
    have p := cutPost x y h u py j hk
    have l := p.cleared.low
    obtain ⟨_,a⟩ := c.reading
    refine ⟨high x c hk.epi.target p.cleared,
      cutPhase x c.low l.up l.down, fun d b => ?_, ?_, fun χ px => ?_⟩
    · exact (presents x (fun j => ((P).coords j t.box).second (fun _ => q)) (k.post c.low d)).mpr
        (p.presents b)
    · obtain ⟨_,z,_⟩ := j
      change Tendsto (fun n =>
        max 0 (((X).P n).mass (c.low.1 n) - (g.pad n).size)) U.f _
      apply positive_part
      rw [bar_sub,sub_nonpos,← c.low.mass]
      exact shelf x y h u z.battery (p.presents a)
    · obtain ⟨_,b,_⟩ := h.keeps px
      have d := (c.low.value (bounded U b)).symm.trans
        (pair_value x y h u enough py j px (p.presents a))
      simpa [Gauge.one] using! ((G).bar_tendsto ..).mp d

omit h u

public theorem cutApi : CutAPI where
  clear := by
    rintro S _ _ _ _ ⟨D,w,i⟩ s x U h
    obtain ⟨A,_,a⟩ := h.projects.enhanced
    change A.triCat = D at a
    subst D
    exact clear_result (v := ⟨S⟩) ⟨A,w,i,x,h⟩
  listener := by
    rintro S _ _ _ _ ⟨D,w,i⟩ ⟨E,z,j⟩ s t x y g U h u
    obtain ⟨A,_,a⟩ := h.left.projects.enhanced
    obtain ⟨B,_,b⟩ := h.right.projects.enhanced
    change A.triCat = D at a
    change B.triCat = E at b
    subst D
    subst E
    exact listener_result (v := ⟨S⟩) ⟨A,w,i,x,h.left⟩ ⟨B,z,j,y,h.right⟩ h u

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
