module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Interpolation
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

/-!
# Segre trick for Picard charts

Choose some points yᵢ on X and an auxiliary point z.
Consider a line bundle N on X such that:

* N has no higher cohomology;
* N has generating sections sᵢ satisfying
  sᵢ(yⱼ) = 0 (i ≠ j), sᵢ(z) = 1;
* N interpolates on z together with all but one of the yᵢ.

Also impose these conditions on N' = H/N for a fixed line bundle H.
The products sᵢs'ⱼ are the *print* of N; a point of a space
of Segre tuples.

In this file we study these conditions, in families. They are open.
Furthermore, the print and the line bundle mutually determine
one another.

Later we will take H = M² for M very positive. By looking near
the print of M we will obtain an open chart in Pic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

variable {T U : Base k} {X : SchFT k}

/-- Strict normalization. -/
def Normalized (z : Point X) (N : (prod X T).Line) : Prop :=
  (sec z T).lineMap N = 1

theorem Normalized.pull {z : Point X} {N : (prod X T).Line}
    (h : Normalized z N) (f : U ⟶ T) :
    Normalized z ((act X f).lineMap N) := by
  rw [Normalized, ← line_comp, sec_act, line_comp, h, map_one]

section Units
variable {Y Z W : Scheme.{0}}

def unit (f : Y ⟶ Z) : Z.Rawˣ →* Y.Rawˣ := Units.map f.rawMap.toMonoidHom

@[simp] theorem unit_val (f : Y ⟶ Z) (u) : (unit f u).val = f.rawMap u.val := rfl

theorem unit_comp (f : Y ⟶ Z) (g : Z ⟶ W) (u) : unit (f ≫ g) u = unit f (unit g u) :=
  Units.ext (raw_comp ..)

@[simp] theorem unit_id (u) : unit (𝟙 Y) u = u :=
  Units.ext (by rw [unit_val,Scheme.Hom.id_rawMap]; rfl)

theorem principal_unit (f : Y ⟶ Z) (u) :
    Y.principalLine (unit f u) = f.lineMap (Z.principalLine u) :=
  (f.lineMap_principalLine u).symm

theorem Normalized.unit_iso {z : Point X} {N M : (prod X T).Line}
    (h : Normalized z N) (h' : Normalized z M) (e : N.Isomorphic M) :
    ∃ u, (prod X T).principalLine u * N = M ∧ unit (sec z T) u = 1 := by
  obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp e
  use u / unit (snd X T) (unit (sec z T) u)
  rw [Normalized, map_mul, h, mul_one] at h'
  rw [map_div, principal_unit, principal_unit, h', map_one, div_one, map_div,
    ← unit_comp, sec_snd, unit_id, div_self']
  exact ⟨rfl,rfl⟩

end Units

structure Pitch (X : SchFT k) where
  H : (Fiber X).Line
  I : Type
  [fin : Finite I]
  [ne : Nonempty I]
  z : Point X
  y : I → Point X

namespace Pitch

attribute [instance] fin ne
variable (P : Pitch X)

def other (N : (prod X T).Line) := constant P.H T / N

structure Rows (N : (prod X T).Line) (s : P.I → (prod X T).Raw) : Prop where
  reg : ∀ i, N.Reg (s i)
  z : ∀ i, (sec P.z T).rawMap (s i) = 1
  y : ∀ i j, i ≠ j → (sec (P.y j) T).rawMap (s i) = 0

open Classical in
def tuple (i j : P.I) : Point X := if i = j then P.z else P.y j

def Interp (N : (prod X T).Line) : Prop :=
  ∀ i, Interpolates (P.tuple i) N

abbrev Paper (T : Base k) := P.I × P.I → (prod X T).Raw

def Runs (N : (prod X T).Line) : Prop :=
  ∃ s, P.Rows N s ∧ N.Generates s

def Prints (N : (prod X T).Line) (v : P.Paper T) : Prop :=
  ∃ s t, P.Rows N s ∧ P.Rows (P.other N) t ∧
    N.Generates s ∧ (P.other N).Generates t ∧ ∀ i j, s i * t j = v (i,j)

def pull (f : U ⟶ T) (v : P.Paper T) : P.Paper U :=
  fun i => (act X f).rawMap (v i)

variable {P}
variable {N M : (prod X T).Line} {s t : P.I → (prod X T).Raw} {v w : P.Paper T}

theorem Rows.normalized (h : P.Rows N s) : Normalized P.z N := by
  obtain ⟨i⟩ := P.ne
  have r := (h.reg i).pull (sec P.z T)
  rw [h.z] at r
  exact (LineBundle.Reg.eq_principalLine (u:=1) r).trans (map_one _)

theorem Rows.scale (h : P.Rows N s) (u) (hu : unit (sec P.z T) u = 1) :
    P.Rows ((prod X T).principalLine u * N) (fun i => u.val * s i) where
  reg i := scale_reg u (h.reg i)
  z i := by rw [map_mul, h.z, mul_one, ← unit_val, hu]; rfl
  y i j e := by rw [map_mul,h.y i j e,mul_zero]

theorem Rows.pull (h : P.Rows N s) (f : U ⟶ T) :
    P.Rows ((act X f).lineMap N) (fun i => (act X f).rawMap (s i)) where
  reg i := (h.reg i).pull _
  z i := by rw [← raw_comp, sec_act, raw_comp, h.z, map_one]
  y i j e := by rw [← raw_comp, sec_act, raw_comp, h.y i j e, map_zero]

theorem Rows.uniq (h : P.Rows N s) (h' : P.Rows N t) (b : P.Interp N) : s = t := by
  funext i
  apply ((b i).2 _ (fun _ => (h.reg i).pull _)).unique ⟨h.reg i, fun _ => rfl⟩
  refine ⟨h'.reg i, fun j => ?_⟩
  unfold tuple; split
  · rw [h'.z,h.z]
  · rename_i e; rw [h'.y i j e,h.y i j e]

theorem Interp.iso (h : P.Interp N) (e : N.Isomorphic M) : P.Interp M :=
  fun i => (h i).iso e

theorem Interp.rows (h : P.Interp N) (hn : Normalized P.z N) :
    ∃ s, P.Rows N s := by
  classical
  have r (i : P.I) := (h i).2 (fun j => if i = j then 1 else 0) (fun j => by
    unfold tuple; split
    · rw [hn]; exact LineBundle.reg_one _
    · exact LineBundle.reg_zero _)
  choose s hs using fun i => (r i).exists
  refine ⟨s, fun i => (hs i).1, fun i => ?_, fun i j e => ?_⟩
  · simpa [tuple] using (hs i).2 i
  · simpa [tuple,e] using (hs i).2 j

theorem other_normalized (P : Pitch X) (h : Normalized P.z N) :
    Normalized P.z (P.other N) := by
  rw [Normalized, other, map_div, constant_sec, h, div_one]

theorem pull_other (P : Pitch X) (f : U ⟶ T) (N) :
    (act X f).lineMap (P.other N) = P.other ((act X f).lineMap N) := by
  rw [other, map_div, pull_constant]; rfl

theorem iso_other (P : Pitch X) (e : N.Isomorphic M) :
    (P.other N).Isomorphic (P.other M) := by
  simp only [other, div_eq_mul_inv]
  exact .mul (.refl _) e.inv

theorem Runs.iso (h : P.Runs N) (e : N.Isomorphic M) (hm : Normalized P.z M) :
    P.Runs M := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨u,rfl,hu⟩ := a.normalized.unit_iso hm e
  exact ⟨_,a.scale u hu,b.scale u⟩

theorem runs_prints (h : P.Runs N) (h' : P.Runs (P.other N)) :
    ∃ v, P.Prints N v := by
  obtain ⟨s,a,b⟩ := h
  obtain ⟨t,c,d⟩ := h'
  exact ⟨fun i => s i.1 * t i.2, _, _, a,c,b,d,fun _ _ => rfl⟩

namespace Prints

theorem runs (h : P.Prints N v) : P.Runs N ∧ P.Runs (P.other N) := by
  obtain ⟨_,_,a,c,b,d,_⟩ := h
  exact ⟨⟨_,a,b⟩,⟨_,c,d⟩⟩

theorem normalized (h : P.Prints N v) : Normalized P.z N := by
  obtain ⟨_,_,a,-⟩ := h
  exact a.normalized

theorem pull (h : P.Prints N v) (f : U ⟶ T) :
    P.Prints ((act X f).lineMap N) (P.pull f v) := by
  obtain ⟨_,_,a,b,c,d,e⟩ := h
  rw [Prints, ← pull_other]
  exact ⟨_, _, a.pull f, b.pull f, c.pull _, d.pull _, fun i j => by
    rw [← map_mul, e]; rfl⟩

theorem isomorphic (h : P.Prints N v) (h' : P.Prints M v) : N.Isomorphic M := by
  obtain ⟨_,_,_,_,s,t,e⟩ := h
  obtain ⟨_,_,_,_,s',t',e'⟩ := h'
  have w : Limits.prod.lift s.hom t.hom = Limits.prod.lift s'.hom t'.hom := by
    apply (cancel_mono (PSpace.segre _ _)).mp
    exact ((s.hasCoords.segre t.hasCoords).eq_iff
      (s'.hasCoords.segre t'.hasCoords)).mpr ⟨1,fun _ => by rw [e,e',Units.val_one,one_mul]⟩
  have ws := congrArg (fun f => f ≫ Limits.prod.fst) w
  rw [Limits.prod.lift_fst, Limits.prod.lift_fst] at ws
  apply s.hom_lineMap.symm.trans; rw [ws]; exact s'.hom_lineMap

theorem uniq (h : P.Prints N v) (h' : P.Prints M w)
    (e : M.Isomorphic N) (hN : P.Interp N) (hO : P.Interp (P.other N)) : v = w := by
  obtain ⟨u,hu,uz⟩ := h'.normalized.unit_iso h.normalized e
  obtain ⟨_,_,a,b,_,_,hv⟩ := h
  obtain ⟨_,_,c,d,_,_,hw⟩ := h'
  have ha := c.scale _ uz
  have hb := d.scale u⁻¹ (by rw [map_inv,uz,inv_one])
  rw [hu] at ha
  have hbo : (prod X T).principalLine u⁻¹ * P.other M = P.other N := by
    rw [← hu, map_inv, other, other]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_left_comm]
  rw [hbo] at hb
  funext ⟨i,j⟩
  rw [← hv, ← hw, a.uniq ha hN, b.uniq hb hO,
    mul_mul_mul_comm, Units.mul_inv, one_mul]

end Prints

/-! ### Openness -/

theorem generation_open [IsProjective X.π]
    {ι : Type} {v : ι → (prod X T).Raw} (hv : ∀ i, N.Reg (v i)) :
    ∃ W : T.left.Opens, ∀ {U : Base k} (f : U ⟶ T),
      ((act X f).lineMap N).Generates (fun i => (act X f).rawMap (v i)) ↔
        Set.range f.left ⊆ W := by
  let good := {x : prod X T | ∃ i, IsUnit (v i x)}
  have op : IsOpen good := isOpen_iff_forall_mem_open.mpr (by
    rintro x ⟨i,hi⟩
    exact ⟨_, fun _ h => ⟨i,(hv i).mem_unitOpen.mp h⟩, (Scheme.unitOpen _ _).isOpen,
      (hv i).mem_unitOpen.mpr hi⟩)
  have := IsProjective.isProper (snd X T)
  refine ⟨⟨_, ((snd X T).isClosedMap _ op.isClosed_compl).isOpen_compl⟩, ?_⟩
  intro U f
  constructor
  · rintro h _ ⟨y,rfl⟩ ⟨x,hx,e⟩
    obtain ⟨z,rfl,-⟩ := Scheme.exists_preimage_of_isPullback (act_pb X f) x y e
    obtain ⟨i,hi⟩ := h.exists_isUnit z
    exact hx ⟨i,((act X f).isUnit_rawMap ..).mp hi⟩
  · intro h
    refine ⟨fun i => (hv i).pull _, fun z => ?_⟩
    have : act X f z ∈ good := by
      by_contra hn
      exact h (Set.mem_range_self (snd X U z)) ⟨_,hn, by
        rw [← Scheme.Hom.comp_apply, act_snd, Scheme.Hom.comp_apply]⟩
    obtain ⟨i,hi⟩ := this
    exact ⟨i,((act X f).isUnit_rawMap ..).mpr hi⟩

section
open Filter

variable [QC.CohFinite.{0}] [Smooth X.π] [IsProjective X.π] [IsLocallyNoetherian T.left]
    {K : Type} [Field K] {p : Sp K ⟶ Sp k} {z : base p ⟶ T}

theorem Interp.shrink (h : P.Interp ((act X z).lineMap N)) :
    ∀ᶠ n : Nbd T (center z) in atTop, P.Interp ((act X n.j).lineMap N) :=
  eventually_all.mpr fun i => (h i).shrink

theorem Runs.shrink (hn : Normalized P.z N)
    (h : P.Runs ((act X z).lineMap N))
    (hi : P.Interp ((act X z).lineMap N)) :
    ∀ᶠ n : Nbd T (center z) in atTop, P.Runs ((act X n.j).lineMap N) := by
  obtain ⟨n, b⟩ := hi.shrink.exists
  obtain ⟨s, hs⟩ := b.rows (hn.pull _)
  obtain ⟨W, hw⟩ := generation_open hs.reg
  obtain ⟨r, e⟩ := n.liftPt
  have hr : Set.range r.left ⊆ W := by
    obtain ⟨t, ht, g⟩ := h
    have hsr := hs.pull r
    rw [line_trans e] at hsr
    rw [← hw, line_trans e, hsr.uniq ht hi]
    exact g
  filter_upwards [Nbd.shrink n.j W W.isOpen
    (show center z ∈ n.j.left '' W from ⟨center r, hr ⟨_,rfl⟩,
      by rw [← center_comp]; exact congrArg center e⟩)] with m hm
  obtain ⟨i,a,h⟩ := hm
  rw [← line_trans a]
  exact ⟨_,hs.pull i,(hw _).mpr h⟩

end

/-! ### Print equations -/

structure Legal (P : Pitch X) (v : P.Paper T) : Prop where
  gen : (constant P.H T).Generates v
  minors : ∀ i j k l, v (i,j) * v (k,l) = v (i,l) * v (k,j)
  z : ∀ p, (sec P.z T).rawMap (v p) = 1
  y : ∀ i j k, (i ≠ k ∨ j ≠ k) → (sec (P.y k) T).rawMap (v (i,j)) = 0

theorem Prints.legal (h : P.Prints N v) : P.Legal v := by
  obtain ⟨s,t,a,b,c,d,e⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have g := c.mul d
    rw [other, mul_div_cancel] at g
    simpa only [e] using g
  · intro i j k l
    rw [← e, ← e, ← e, ← e, mul_mul_mul_comm, mul_comm (t j), mul_mul_mul_comm]
  · rintro ⟨i,j⟩
    rw [← e, map_mul, a.z,b.z, mul_one]
  · intro i j k h
    rw [← e, map_mul]
    rcases h with h | h
    · rw [a.y i k h, zero_mul]
    · rw [b.y j k h, mul_zero]

open Filter Topology

private theorem ratio {Y : Scheme.{0}} {L : Y.Line} {u : Y.Rawˣ} {v t : Y.Raw} {x : Y}
    (hu : L.RegAt x (u.val * t)) (hv : L.RegAt x (v * t)) (ht : IsUnit (t x)) :
    Y.𝒪.RegAt x ((u⁻¹).val * v) := by
  apply LineBundle.RegAt.of_mul (M:=1) _ hu ((LineBundle.isUnit_apply (R:=Y.𝒪) u x).mul ht)
  rw [mul_one, mul_mul_mul_comm, Units.mul_inv, one_mul, mul_comm]
  exact hv

/-- Factor a Segre product of raw functions generating a line bundle. -/
private theorem factors {Y : Scheme.{0}} {L : Y.Line} {ι : Type} [Finite ι]
    (s t : ι → Y.Raw)
    (g : L.Generates (fun p : ι × ι => s p.1 * t p.2)) :
    ∃ N : Y.Line, N.Generates s ∧ (L / N).Generates t := by
  have r (i j : ι) (x : Y) : L.RegAt x (s i * t j) := g.reg (i,j) x
  have n (x : Y) : ∃ i j, IsUnit (s i x) ∧ IsUnit (t j x) := by
    obtain ⟨⟨i,j⟩,h⟩ := g.exists_isUnit x
    exact ⟨i,j,IsUnit.mul_iff.mp h⟩
  let F (x : Y) (u : Y.Rawˣ) := ∀ j, L.RegAt x (u.val * t j)
  have cover (x : Y) : ∃ u, F x u := by
    obtain ⟨i,j,hi,hj⟩ := n x
    refine ⟨LineBundle.unitize (s i), fun k => (r i k x).congr ?_⟩
    filter_upwards [(r i j x).eventually_isUnit (hi.mul hj)] with y h
    exact congrArg (· * t k y) (LineBundle.unitize_apply (IsUnit.mul_iff.mp h).1).symm
  let a : LineBundle.Atlas Y.𝒪 := {
    Frame := F
    eventually := fun h => eventually_all.mpr fun j => (h j).eventually
    cover := cover
    compat := by
      intro x _ _ hu hv
      obtain ⟨_,j,_,h⟩ := n x
      exact ratio (hu j) (hv j) h }
  have rs (i : ι) : a.line.Reg (s i) := by
    intro x
    obtain ⟨u,hu⟩ := cover x
    obtain ⟨_,j,_,h⟩ := n x
    exact (a.regAt_line hu).frame_iff.mpr (ratio (hu j) (r i j x) h)
  have rt (j : ι) : (L / a.line).Reg (t j) := by
    intro x
    obtain ⟨i,_,h,_⟩ := n x
    exact LineBundle.RegAt.of_mul (by rw [mul_div_cancel]; exact r i j x) (rs i x) h
  exact ⟨_, ⟨rs, fun x => by obtain ⟨_,_,h,_⟩ := n x; exact ⟨_,h⟩⟩,
    rt, fun x => by obtain ⟨_,_,_,h⟩ := n x; exact ⟨_,h⟩⟩

theorem Legal.prints (h : P.Legal v) : ∃ N, P.Prints N v := by
  choose p hp using h.gen.exists_isUnit
  let s : P.I → (prod X T).Raw := fun i x => v (i,(p x).2) x
  let t : P.I → (prod X T).Raw := fun j x => v ((p x).1,j) x * ((hp x).unit⁻¹).val
  have e (i j) : s i * t j = v (i,j) := by
    funext x
    have hh : v (i,(p x).2) x * v ((p x).1,j) x = v (i,j) x * v (p x) x :=
      congrFun (h.minors i _ (p x).1 j) x
    change v _ x * (v _ x * _) = _
    rw [← mul_assoc, hh, mul_assoc, show v (p x) x * _ = 1 from (hp x).unit.mul_inv, mul_one]
  have sz (i) : (sec P.z T).rawMap (s i) = 1 := by
    funext x
    exact congrFun (h.z (i,(p (sec P.z T x)).2)) x
  obtain ⟨N,gs,gt⟩ := factors s t (L:=constant P.H T)
    (by simpa only [e] using h.gen)
  refine ⟨N, s, t, ⟨gs.reg,sz,?_⟩, ⟨gt.reg,?_,?_⟩, gs, gt, e⟩
  · intro i k d
    apply (gt.pull (sec (P.y k) T)).cancel
    intro j
    rw [zero_mul, ← map_mul, e, h.y _ _ _ (.inl d)]
  · intro j
    rw [← one_mul ((sec P.z T).rawMap (t j)), ← sz j, ← map_mul, e]
    rw [h.z,sz]
  · intro j k d
    apply (gs.pull (sec (P.y k) T)).cancel
    intro i
    rw [zero_mul, mul_comm, ← map_mul, e, h.y _ _ _ (.inr d)]

theorem Legal.pull (h : P.Legal v) (f : U ⟶ T) : P.Legal (P.pull f v) := by
  obtain ⟨_,e⟩ := h.prints
  exact (e.pull f).legal

theorem pull_comp {V : Base k} (P : Pitch X) (f : V ⟶ U) (g : U ⟶ T) (v) :
    P.pull (f ≫ g) v = P.pull f (P.pull g v) :=
  funext fun _ => by unfold pull; rw [act_comp,raw_comp]

end Pitch
end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
