module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Extract
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voice
public import OAI.ArithmeticGeometry.Langlands.Word.RedLin

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Boxes

/-!
# Scheduling reductions of voices

Single and paired stamps, schedules of slot families, and basic laws.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open Word NumberField

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}

structure Mic (G ι R : Type) where
  row : G → ι → R
  col : G → ι → R
  pj : G → ι → R

def Voice.mic (V : Voice S K ι) (t : ℕ) : Mic G ι (Word K t) where
  row g := redVec t (V.row g)
  col g := redVec t (V.col g)
  pj g := pad _ (redVec t (V.wind.row g))

namespace Mic

variable {R : Type} [CommRing R] (M : Mic G ι R)

structure Good (S : Script G E) (fine : ℕ) (rd : 𝓞 E →+* R) (pass : ι → R) : Prop where
  row_eq {g g'} : S.near fine g g' → M.row g = M.row g'
  col_eq {g g'} : S.near fine g g' → M.col g = M.col g'
  primitive (g) : PrimitiveVec (M.pj g)
  projected (g) : (1 - pass) * M.row g = M.pj g
  tick {g h t} : S.tick (g*h⁻¹) t → rd t = M.row g ⬝ᵥ M.col h
  invariant {i} : i ∈ S.I → ∀ g, M.pj (i*g) = M.pj g

variable {b : Board} {Q : Show G b} {n slots coarse fine t : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)

structure Reads (V : Voice S K ι) (tail : R →+* Word K t) : Prop where
  row (g) : tail ∘ M.row g = redVec t (V.row g)
  col (g) : tail ∘ M.col g = redVec t (V.col g)

def calls (Q : Show G b) (seed : ι → G) (r : ℝ) : Calls b ι R where
  low i := Q.low (seed i)
  col _ x := M.col (Q.lo_surj x).choose
  row _ x := M.row (Q.hi_surj x).choose
  proj _ o := M.pj (Q.pick o)
  radius h := r * Q.price h

namespace Good

variable {M} {rd : 𝓞 E →+* R} {pass}
  (hm : M.Good S fine rd pass)
  (seed : ι → G) (r : ℝ)

include hm play

theorem row {h} {x : b.H h} {g} (hg : Q.hi x g) :
    (M.calls Q seed r).row h x = M.row g :=
  hm.row_eq (play.hi_near (Q.hi_surj x).choose_spec hg)

theorem col {i} {x : b.L ((M.calls Q seed r).low i)} {g} (hg : Q.lo x g) :
    (M.calls Q seed r).col i x = M.col g :=
  hm.col_eq (play.lo_near (Q.lo_surj x).choose_spec hg)

theorem proj {h} {o : b.O h} {g} (hg : Q.atOrbit o g) :
    (M.calls Q seed r).proj h o = M.pj g := by
  obtain ⟨x,hx,gx⟩ := Q.pick_spec o
  obtain ⟨i,hi,hg'⟩ := play.orbit x (hx.symm ▸ hg)
  change M.pj _ = _
  rw [← hm.invariant hi g, ← hm.projected, ← hm.projected,
    hm.row_eq (play.hi_near gx hg')]

variable {r}

theorem basic (hr : 0 ≤ r) :
    (M.calls Q seed r).Basic rd r (Calls.slack n) pass where
  vertex := Q.vertex
  low_vertex := Q.low_vertex
  orb_surjective := Q.orb_surj
  primitive _ _ := hm.primitive _
  projected h x := by
    obtain ⟨g,hg⟩ := Q.hi_surj x
    rw [hm.row play _ _ hg, hm.projected]
    exact (hm.proj play _ _ ⟨_,rfl,hg⟩).symm
  nonneg _ := mul_nonneg hr (Q.price_nn _)
  trace h i x y e := by
    obtain ⟨u,v,t,hu,hv,tick,bd⟩ := play.edge e
    refine ⟨t, ?_, ?_⟩
    · rw [hm.col play _ _ hu, hm.row play _ _ hv]
      exact hm.tick tick
    · change _ ≤ r * _ * _
      rw [mul_assoc, mul_comm _ r]
      exact mul_le_mul_of_nonneg_left bd hr

end Good

end Mic

variable {b : Board} {Q : Show G b} {n slots coarse fine t : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)

def Show.Plays.family {J : Type} (p : Option G) (d : J → ℕ) (hd : ∀ j, d j ≤ slots) :
    Family b J where
  base := Q.slot p 0
  late_base := play.late p (Nat.zero_le _)
  side j := Q.slot p (d j)
  late j := play.late p (hd j)
  link j := (play.slot_match p (hd j)).choose
  matching j := (play.slot_match p (hd j)).choose_spec.1

variable {R : Type} [CommRing R]

theorem Mic.Good.slot {M : Mic G ι R} {rd : 𝓞 E →+* R} {pass} (hm : M.Good S fine rd pass)
    {seed} {r} (hr : 0 ≤ r)
    {J : Type} {p : Option G} {d : J → ℕ} {hd : ∀ j, d j ≤ slots}
    {o g} (hg : Q.atOrbit o g) {x}
    (hx : x ∈ (M.calls Q seed r).feasible rd (play.family p d hd) o)
    (j : J) :
    InBox rd (r * cap * S.speed ^ d j) (M.pj (S.w ^ d j * g) ⬝ᵥ x) := by
  have h : Q.atOrbit ((play.family p d hd).link j o) (S.w ^ d j * g) :=
    (play.slot_match p (hd j)).choose_spec.2 _ _ hg
  rw [← hm.proj play seed r h, mul_assoc]
  exact (hx j).mono (mul_le_mul_of_nonneg_left (play.slot_price p (hd j)) hr)

theorem primitive_red {x : ι → K} (h : ‖x‖ = 1) : PrimitiveVec (redVec t x) :=
  (redVec_self h.le).exists_dot_one h

theorem primitive_pad {v : Finset ι} {x : v → R} (h : PrimitiveVec x) :
    PrimitiveVec (pad v x) := by
  obtain ⟨y,h⟩ := h
  exact ⟨pad _ y, by rw [pad_dot, cut_pad, h]⟩

theorem mask_pad (v : Finset ι) (x : active v → R) :
    mask v * pad (active v) x = 0 := by
  funext i
  by_cases h : i ∈ v <;> simp [pad_apply, mask, mem_active, h]

theorem codec_red (c : Codec E K) (x : 𝓞 E) : Red (c.emb x) (c.red t x) :=
  red_mk (c.int x)

variable {V : Voice S K ι}

theorem Voice.Good.mic (hv : V.Good) (le : t ≤ fine) :
    (V.mic t).Good S fine (V.c.red t) (mask V.v) where
  row_eq h :=
    ((redVec_self (hv.norm_row _).le).eq_iff (redVec_self (hv.norm_row _).le)).mpr
      ((hv.row_close h).trans (grain_le le))
  col_eq h :=
    ((redVec_self (hv.norm_col _).le).eq_iff (redVec_self (hv.norm_col _).le)).mpr
      ((hv.col_close h).trans (grain_le le))
  primitive _ := primitive_pad (primitive_red (hv.primitive _))
  projected g := by
    change _ * redVec _ _ = pad _ _
    rw [← hv.cut_row]
    funext i
    by_cases h : i ∈ V.v <;> simp [pad_apply, mask, mem_active, h]
    rfl
  tick {g h t} tick := by
    apply (codec_red _ _).unique
    rw [hv.tick tick]
    exact (redVec_self (hv.norm_row _).le).dot (redVec_self (hv.norm_col _).le)
  invariant hi g := by
    change pad _ _ = pad _ _
    rw [hv.invariant hi]

theorem Voice.reads {s} (le : s ≤ t) :
    (V.mic t).Reads V (Word.reduce le).toRingHom where
  row _ := funext fun _ ↦ reduce_red le _
  col _ := funext fun _ ↦ reduce_red le _

variable {T : Type} [CommRing T]

/-- Pair up vectors. -/
def zip (x : ι → R) (y : ι → T) : ι → R × T := fun i ↦ (x i,y i)

theorem zip_dot (x : ι → R) (y : ι → T) (z) :
    zip x y ⬝ᵥ z = (x ⬝ᵥ (Prod.fst ∘ z), y ⬝ᵥ (Prod.snd ∘ z)) := by
  ext <;> simp [zip, dotProduct, Prod.fst_sum, Prod.snd_sum]

theorem zip_primitive {x : ι → R} {y : ι → T} (hx : PrimitiveVec x) (hy : PrimitiveVec y) :
    PrimitiveVec (zip x y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨zip u v, by rw [zip_dot]; exact Prod.ext hu hv⟩

def Mic.prod (M : Mic G ι R) (N : Mic G ι T) : Mic G ι (R × T) where
  row g := zip (M.row g) (N.row g)
  col g := zip (M.col g) (N.col g)
  pj g := zip (M.pj g) (N.pj g)

omit [NumberField E] in
theorem Mic.Good.prod {M : Mic G ι R} {N : Mic G ι T} {rd pass rd' pass'}
    (h : M.Good S fine rd pass) (k : N.Good S fine rd' pass') :
    (M.prod N).Good S fine (rd.prod rd') (zip pass pass') where
  row_eq s := congrArg₂ zip (h.row_eq s) (k.row_eq s)
  col_eq s := congrArg₂ zip (h.col_eq s) (k.col_eq s)
  primitive _ := zip_primitive (h.primitive _) (k.primitive _)
  projected _ := congrArg₂ zip (h.projected _) (k.projected _)
  invariant hi _ := congrArg₂ zip (h.invariant hi _) (k.invariant hi _)
  tick t := by
    change _ = zip _ _ ⬝ᵥ _
    rw [zip_dot]
    exact Prod.ext (h.tick t) (k.tick t)

def mixed (V : Voice S K ι) (U : Voice S L ι) (t s : ℕ) : Mic G ι (Mix K L t s) :=
  (V.mic t).prod (U.mic s)

variable {U : Voice S L ι} {s : ℕ}

theorem mixed_fst : (mixed V U t s).Reads V (RingHom.fst _ _) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem mixed_snd : (mixed V U t s).Reads U (RingHom.snd _ _) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem mixed_good (hv : V.Good) (hu : U.Good) (le : t ≤ fine) (le' : s ≤ fine) :
    (mixed V U t s).Good S fine (Mix.red V.c U.c) (Mix.pass V.v U.v) :=
  (hv.mic le).prod (hu.mic le')

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
