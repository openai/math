module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Stage
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
import OAI.NumberTheory.Langlands.AG.QIdealFlat

/-!
Each activation step principalizes a global equivariant ideal containing t.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {s : Parameter H}
  {B B' : R.Alg}

variable {x : X B} {a : B} {z : WittVector R.p B} {r : B}
  {d : EStamp G} {i n : ℕ}
  {w : Through T j t u Z} {I : QIdeal Z}

/-- Sound both on the space and on the space of arrows. -/
def edgeParam (t : Parameter G) : Parameter (GD.discrete G.arr) where
  val x := t.val (G.src.app x)
  map φ x := by rw [t.map, G.src.naturality]
  inv h := congrArg (fun x => t.val (G.src.app x)) (h.src.symm.trans h.tgt)

structure Arena (t : Parameter G) : Prop extends Hall t where
  edge : Hall (edgeParam t)

lemma Arena.of_good (cx : Charted X) (cg : Charted G.arr) (g : t.Good) :
    Arena t :=
  ⟨⟨cx,g.dense⟩,cg,g.dense_arr⟩

/-- Formula for the center J at a peak with equation b for d. -/
def CenterOn (w : Through T j t u Z) (I : QIdeal Z) (d : EStamp G) (J : QIdeal X) :
    Prop :=
  ∀ ⦃B : R.Alg⦄ ⦃x : X B⦄ ⦃a z r⦄ (p : Peak T j t u x a z r) ⦃b⦄ (_ : Equation d x b),
    J.val x = p.wideAt.ferry.center (p.pool w I) b

variable {J : QIdeal X}

lemma CenterOn.pull {f : Y ⟶ X} (q : CenterOn w I d J)
    (g : H.Map G f) (h : Along s t f) :
    CenterOn (w.pull g h) I (d.pull g) (J.pull f) :=
  fun _ _ _ _ _ p _ e => q (p.push h) e

private def candidates (t : Parameter G) (u d : EStamp G) : Net X where
  good x := Sound t x ∧ (∃ r, Equation u x r) ∧ ∃ b, Equation d x b

private theorem formula (l : Level w I d i) (c : Cap t u n)
    (p : Peak T j t u x a z r) {b} (e : Equation d x b)
    {x' : X B'} {a' z' r'} (p' : Peak T j t u x' a' z' r') {b'} (e' : Equation d x' b')
    (φ : B ⟶ B') (h : X.map φ x = x') :
    Ideal.map φ.hom (p.wideAt.ferry.center (p.pool w I) b) =
      p'.wideAt.ferry.center (p'.pool w I) b' := by
  have ha : φ a = a' := by rw [← p.at_param, t.map, h, p'.at_param]
  rw [← p.map_pool p' φ h]
  exact (l.approx_all c p e).map_center _ φ.hom.toRingHom _ ha
    (fun _ => (changeTag_stamp ..).symm) ((e.map φ h).symm.trans e')
    (p'.wideAt.regular_of_dvd p'.reg ((p'.equation.dvd e' l.le).trans (p'.dvd_pow c)))

variable [ChartedAPI R.k]

private lemma candidates_thick (h : Hall t) (u d : EStamp G) :
    (candidates t u d).Thick := by
  apply Net.thick_framed R.p _ h.charted (fun b : Bool => if b then d.L.val else u.L.val)
  · intro _ _ et p f
    exact ⟨h.sound _ et p, ⟨_,u.stamp.val_frame (f false).some⟩,
      _, d.stamp.val_frame (f true).some⟩
  · refine ⟨fun g => g.1.perfect, ?_⟩
    rintro _ _ φ x ⟨s,⟨_,e⟩,_,f⟩ et p
    exact ⟨s.flat φ et.smooth.flat.spec p, ⟨_,e.map φ rfl⟩, _, f.map φ rfl⟩

lemma Level.center (l : Level w I d i) (h : Hall t) (c : Cap t u n) :
    ∃ J, CenterOn w I d J := by
  let g {B} (x : X B) (hx : (candidates t u d).good x) :=
    hx.1.peak (T := T) (j := j) hx.2.1.choose_spec
  obtain ⟨J,q⟩ := (candidates_thick h u d).desc_ideal
    (fun x hx => (g x hx).wideAt.ferry.center ((g x hx).pool w I) hx.2.2.choose)
    (fun φ _ _ h hx hy =>
      formula l c _ hx.2.2.choose_spec _ hy.2.2.choose_spec φ h)
  refine ⟨J, ?_⟩
  intro B x a z r p b e
  have hx : (candidates t u d).good x := ⟨p.sound,⟨_,p.equation⟩,_,e⟩
  rw [q x hx]
  apply Eq.trans _ (formula l c (g x hx) hx.2.2.choose_spec p e (𝟙 _) (X.map_id x))
  exact (Ideal.map_id _).symm

lemma CenterOn.fg (q : CenterOn w I d J) (l : Level w I d i) (h : Hall t)
    (c : Cap t u n) (hi : I.FG) : J.FG := by
  apply (candidates_thick h u d).covers.fg_ideal
  rintro _ x ⟨s, ⟨r,er⟩, b,e⟩
  have p := s.peak (T := T) (j := j) er
  rw [q p e]
  exact (l.approx_all c p e).fg
    (p.wideAt.regular_of_dvd p.reg ((er.dvd e l.le).trans (p.dvd_pow c)))
    (p.pool_fg hi)

lemma CenterOn.contains (q : CenterOn w I d J) (h : Hall t) (x : X B) :
    t.val x ∈ J.val x := by
  obtain ⟨f,hf⟩ := ((candidates_thick h u d).covers x).exists_cover
  apply f.mem_ideal
  intro i
  obtain ⟨a⟩ := hf i
  rw [← J.naturality, ← a.map_ideal, t.map, ← congrArg t.val a.eqn, ← t.map]
  apply Ideal.mem_map_of_mem
  obtain ⟨s,⟨r,er⟩,b,e⟩ := a.good
  rw [q (s.peak er) e]
  apply Ferry.center_mem

lemma CenterOn.invariant (q : CenterOn w I d J) (arena : Arena t) :
    G.KeepsIdeal J := by
  apply GD.keepsIdeal_of_le
  apply arena.edge.le_ideal
  intro B _ v hv
  let x := G.src.app v
  let y := G.tgt.app v
  have edge : G.Edge v x y := ⟨rfl,rfl⟩
  have sx : Sound t x := ⟨hv.perfect,hv.reg⟩
  obtain ⟨r,er⟩ := Equation.exists_local u x
  obtain ⟨b,e⟩ := Equation.exists_local d x
  have er' : Equation u y r := (u.invariant.val v).symm.trans er
  have e' : Equation d y b := (d.invariant.val v).symm.trans e
  have p := sx.peak (T := T) (j := j) er
  have p' : Peak T j t u y (t.val x) (pegTag T j (t.val x)) r :=
    { p with
      full := er'
      divides := er'.le
      at_param := (t.inv edge).symm
      tag := by rw [t.inv edge] }
  have eq : p.pool w I = p'.pool w I := by
    unfold Peak.pool Sample.ideal Sample.point
    rw [w.inv edge _ p'.toSample.probe]
  change J.val y ≤ J.val x
  rw [q p e, q p' e', eq]

lemma Level.step (l : Level w I d (i+1)) (h : Hall t)
    {s : EStamp G} (q : CenterOn w I d s.ideal) :
    Level w I (d.mul s) i where
  le := by
    apply h.le_ideal
    intro B _ x sx
    obtain ⟨r,er⟩ := Equation.exists_local u x
    have p := sx.peak (T := T) (j := j) er
    obtain ⟨b,eb⟩ := Equation.exists_local d x
    obtain ⟨v,hv⟩ := er.dvd eb l.le
    rw [er, Ideal.span_singleton_le_iff_mem, EStamp.mul_ideal]
    rw [hv]
    change _ ∈ d.ideal.val x * s.ideal.val x
    apply Ideal.mul_mem_mul
    · rw [eb]
      exact Ideal.mem_span_singleton_self _
    · rw [q p eb]
      exact Ferry.mem_center (by rw [← hv]; exact p.pool_mem)
  approx {B} _ {x} _ _ _ p _ e := by
    obtain ⟨b,eb⟩ := Equation.exists_local d x
    obtain ⟨a,ea⟩ := Equation.exists_local s x
    exact ((l.approx p eb).step ((q p eb).symm.trans ea)).change
      ((eb.mul ea).symm.trans e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
