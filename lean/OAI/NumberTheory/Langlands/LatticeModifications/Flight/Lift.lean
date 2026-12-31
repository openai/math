module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.LoopAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.OrbitAPI
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyCalmAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Route.Waypoint
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.Distance

/-!
# Sky charts

Choose height for plate layouts and a sufficiently fine step to fit
the padded panel in the given region with negative corner. Use it to
witness reachability for the unpadded panel, which gives the chart.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open Route _root_.CategoryTheory DG Probe Pair Plate

section

variable {ι : Type} {d : ι → ℕ} {a : ι → ℚ}

lemma level (g : Layout d) (x : ι → ℤ) (i) :
    g.zoom.ints.level x i = g.step * (x i : ℚ) := by
  rw [Zoom.ints_level]
  simp [Zoom.index_apply, Layout.zoom]

lemma lowest (g : Layout d) {pad : ι → ℕ}
    (le : ∀ i, a i ≤ -(g.step * pad i)) (x : (g.field pad).Point) :
    a ≤ g.zoom.ints.level x.val := by
  intro i
  rw [level]
  refine (le i).trans ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (x.property i).1) g.pos.le

variable [Fintype ι]

lemma room (d : ι → ℕ) (left : Sky.Left a) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ g : Layout d, g.step ≤ ε → ∀ i, a i ≤ -(g.step * d i) := by
  have all : ∀ i, 0 < -a i / (d i + 1) :=
    fun i => div_pos (neg_pos.mpr (left i)) (by positivity)
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun _ _ i => isEmptyElim i⟩
  · obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => -a i / (d i + 1)) Finset.univ_nonempty
    refine ⟨_, all i, fun g step j => ?_⟩
    have := (le_div_iff₀ (by positivity)).mp (step.trans (hi j (Finset.mem_univ _)))
    linarith [g.pos]

variable {C D A : DGCat.{0}} [Stable C] [Stable D] [Stable A]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : C.triCat ⥤ D.triCat} {j : D.triCat ⥤ (cat ℚ d A).triCat}
    {R : Price A.triCat} {H : AF A.triCat.ac E}
    {s : Sky ι D.triCat E}
    (h : R.Zeroth H) (hj : TriCat.Exact j)
    (samples : ∀ x, Nonempty (AI (s.test x) ((Sky.ofProbe hj H).test x)))

include h hj samples

omit [Fintype ι] in
lemma cohom (x) : (s.test x).Cohom := by
  let e := (samples x).some.symm
  have co : ((Sky.ofProbe hj H).test x).Cohom :=
    fun _ _ _ _ _ t => h.exact (eval_exact _ _ _ x (hj t))
  intro _ _ _ f g t
  exact (co t).of_iso (e.app _) (e.app _) (e.app _)
    (e.natural (D.triCat.packMor f)) (e.natural (D.triCat.packMor g))

variable [MeshAPI] [BoxedAPI] [ComparisonAPI]

lemma stations [PricingAPI] (c : R.Complete) (left : Sky.Left a) :
    ∃ τ : ℚ, 0 < τ ∧ ∀ Q : Price D.triCat,
      Q.Display (Probe.price d ⟨R,c⟩ (fun _ => Plate.z τ)) j →
      ∃ (k : Format) (r : Screen k D.triCat E), r.Projects Q ∧ Landmark s r a := by
  obtain ⟨τ,pos,avail⟩ := Layout.availability d
  refine ⟨τ,pos,?_⟩
  intro Q into
  obtain ⟨ε,hε,small⟩ := room d left
  obtain ⟨g,step,plans⟩ := avail τ ⟨pos,le_rfl⟩ ε hε
  let r pad := wide (g.field pad) g.zoom hj H
  have proj pad : ∃ b, ((r pad).screen b).Projects Q := by
    obtain ⟨b,plan⟩ := plans pad
    exact ⟨b, plan.projects h into ((Price.Close.refl Q).mono (by unfold Panel.drift; norm_num))
      (Raster.agrees_refl _)⟩
  have compare pad (x : (g.field pad).Point) :
      Nonempty (AI (s.test (g.zoom.ints.level x.val)) ((r pad).view x)) := by
    dsimp only [r]
    rw [view_wide]
    exact samples _
  obtain ⟨b,big⟩ := proj d
  obtain ⟨b₀,little⟩ := proj 0
  refine ⟨_,_,little,?_⟩
  refine unpadded (fun i => (left i).le) (fun _ => le_rfl) big ?_ ?_ ?_ ?_ _
  · intro x zero
    have eq : g.zoom.ints.level x.val = 0 := funext fun i => by rw [level]; simp [zero]
    rw [← eq]
    exact compare d x
  · exact fun x => .iso (.point (lowest g (small g step) x)) (compare d x).some
  · exact fun x => .iso (.point (lowest g (by simp) x)) (compare 0 x).some
  · intro x
    have lo : 0 ≤ x.val := by
      intro i
      have : -((0:ℕ):ℤ) ≤ x.val i := (x.property i).1
      simpa
    let y : (g.field d).Point :=
      ⟨x.val, fun i => ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans (lo i),
        (x.property i).2⟩⟩
    exact ⟨y,lo,⟨(compare d y).some.symm.trans (compare 0 x).some⟩⟩

lemma charts [PricingAPI] (c : R.Complete)
    (prices : ∀ τ : ℚ, 0 < τ →
      ∃ (P : Price C.triCat) (Q : Price D.triCat),
        P.DirectComplete ∧ Q.DirectComplete ∧ P.Display Q F ∧
        Q.Display (Probe.price d ⟨R,c⟩ (fun _ => Plate.z τ)) j) :
    Charts s F := by
  intro a left
  obtain ⟨τ,pos,found⟩ := stations h hj samples c left
  obtain ⟨P,Q,hP,hQ,display,into⟩ := prices τ pos
  obtain ⟨_,_,little,l⟩ := found Q into
  exact ⟨⟨P,Q,_,_,⟨C,inferInstance,rfl⟩,hP,hQ,display,little,l⟩⟩

omit h hj samples

public theorem skyAPI [Pair.LiftAPI] : SkyAPI where
  path c h hj samples prices := (charts h hj samples c prices).path (cohom h hj samples)

public theorem skyCalmAPI : SkyCalmAPI where
  calm c h hj samples prices := (charts h hj samples c prices).calm

end

variable {ι : Type} {D : TriCat.{0}} {E : Ac.{0}} [Abel E]

lemma doubles {s : Sky ι D E} {v : AF D.ac E}
    (t : Taken s 0 v) {X Y Z : D} {d : X ⟶ Y} {e : Y ⟶ Z}
    (ex : ∀ x, 0 ≤ x → ExactA (s.map x d) (s.map x e)) :
    ExactA (v.map (D.packMor d)) (v.map (D.packMor e)) := by
  induction t with
  | point ge => exact ex _ ge
  | iso _ e ih =>
    exact ih.of_iso (e.app _) (e.app _) (e.app _) (e.natural _) (e.natural _)
  | sum _ ih => exact (bipro.exact_map_iff _ _).mpr ih

lemma periodic {s : GridShape} {G : Grid s D E} (h : G.Good)
    {X : D.ac} (d : Mor X X) (pos : G.Pos X)
    (ex : ∀ i, ExactA ((G.eval i).map d) ((G.eval i).map d)) :
    ∃ Y, ∃ f : Y ⟶ D.unpack X, ∃ g, D.tri f g ∧ g ≫ f = d.untri := by
  have accepts := h.accepts_right (A := fun _ => X) (d := fun _ => d)
    (fun _ => pos) (fun _ => ex) 0
  obtain ⟨_,_,cok,_⟩ := h.realize pos pos accepts
  obtain ⟨I,p,k,hp,hk,rfl,_⟩ := h.image cok
  refine ⟨_,k.untri,p.untri,h.tri_of_coker hk ⟨hp,hk.source,fun i => ?_⟩,rfl⟩
  specialize ex i
  rwa [AF.map_seq, ExactA.epi_seq (hp.epic i), ExactA.seq_mono (hk.monic i)] at ex

public theorem loopAPI [MeshAPI] [BoxedAPI] [ComparisonAPI] : LoopAPI where
  triangle c h hj samples price _ d lit ex := by
    obtain ⟨τ,pos,found⟩ := stations h hj samples c (a := fun _ => -1)
      (fun _ => neg_lt_zero.mpr zero_lt_one)
    obtain ⟨Q,into⟩ := price τ pos
    obtain ⟨_,r,proj,l⟩ := found Q into
    exact periodic proj.good (TriCat.packMor _ d) (l.pos lit)
      (fun i => doubles (l.taken i) ex)

lemma orbit {s : GridShape} {G : Grid s D E} (h : G.Good)
    {X Y : D.ac} {d : Mor X Y} {e : Mor Y X} (x : G.Pos X) (y : G.Pos Y)
    (u : ∀ k, ExactA ((G.eval k).map d) ((G.eval k).map e))
    (v : ∀ k, ExactA ((G.eval k).map e) ((G.eval k).map d)) :
    ∃ S T, ∃ i : S ⟶ D.unpack X, ∃ p : D.unpack X ⟶ T, ∃ j : T ⟶ D.unpack Y, ∃ q,
      D.tri i p ∧ D.tri j q ∧ p ≫ j = d.untri ∧ q ≫ i = e.untri := by
  have checks t k : G.Check d t k ∧ G.Check e t k := by
    induction k with
    | zero => exact ⟨h.check_zero y x u t, h.check_zero x y v t⟩
    | succ k ih =>
      rw [h.check_succ y x u, h.check_succ x y v]
      exact ih.symm
  obtain ⟨_,_,c,_⟩ := h.realize x y (h.accepts_check y fun t k => (checks t k).1)
  obtain ⟨_,_,c',_⟩ := h.realize y x (h.accepts_check x fun t k => (checks t k).2)
  obtain ⟨_,p,j,hp,hj,rfl,_⟩ := h.image c
  obtain ⟨_,q,i,hq,hi,rfl,_⟩ := h.image c'
  refine ⟨_,_,i.untri,p.untri,j.untri,q.untri,
    h.tri_of_coker hi ⟨hp,hi.source,fun k => ?_⟩,
    h.tri_of_coker hj ⟨hq,hj.source,fun k => ?_⟩,rfl,rfl⟩
  · specialize v k
    rwa [AF.map_seq, AF.map_seq, ExactA.epi_seq (hq.epic k), ExactA.seq_mono (hj.monic k)] at v
  · specialize u k
    rwa [AF.map_seq, AF.map_seq, ExactA.epi_seq (hp.epic k), ExactA.seq_mono (hi.monic k)] at u

public theorem orbitAPI [MeshAPI] [BoxedAPI] [ComparisonAPI] : OrbitAPI where
  orbit c h hj samples price _ _ d e x y u v := by
    obtain ⟨τ,pos,found⟩ := stations h hj samples c (a := fun _ => -1)
      (fun _ => neg_lt_zero.mpr zero_lt_one)
    obtain ⟨Q,into⟩ := price τ pos
    obtain ⟨_,r,proj,l⟩ := found Q into
    exact orbit proj.good (d := TriCat.packMor _ d) (e := TriCat.packMor _ e)
      (l.pos x) (l.pos y) (fun k => doubles (l.taken k) u) (fun k => doubles (l.taken k) v)

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
