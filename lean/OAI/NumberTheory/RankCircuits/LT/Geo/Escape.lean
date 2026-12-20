module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Boom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

theorem Escapes.root {b d : E} (hd : d ≠ 0) {z}
    (esc : Escapes (expand z (Ade.diag b, Ade.diag d))) (x : E) :
    x^2 ≠ -d + b*x := by
  intro h
  obtain ⟨y, rfl⟩ : ∃ y, b = x+y := ⟨_, (add_sub_cancel x b).symm⟩
  have : d = x*y := by linear_combination h
  subst d
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hd
  have r : (x+y)^2 = (x/y + (x/y)⁻¹ + 2) * (x*y) := by
    field_simp; ring
  apply esc (x/y) (div_ne_zero hx hy)
  dsimp only [expand]
  rw [mul_pow,← map_pow,r,map_mul]
  ring

namespace Side

variable (s : Side t K) (a : ℝ)

/-- Reading the test via a lattice point. -/
def sight (r : Latch K) (x : G) : G := whirl (Ade.map s.σ) (wall K a r) x

theorem tag_of_escapes (r : Latch K) (x : G) (esc : Escapes (s.cast (s.sight a r x))) :
    ∃ q, s.Tagged q r.1 := by
  rw [sight,cast_whirl,wall_eq,cast_boom,cast_diag] at esc
  obtain ⟨b,d,h⟩ : ∃ b d, traceDet (bfold (GL2.map s.σ) s.n r.1) = (s.i b,s.i d) := by
    have h := bfold_traceDet_fixed _ s.sail.period r.1
    rw [Prod.map_apply',Prod.ext_iff] at h
    simp only [s.sail.fixed] at h
    obtain ⟨⟨b,hb⟩,d,hd⟩ := h
    exact ⟨b,d,Prod.ext hb.symm hd.symm⟩
  have hd : d ≠ 0 := by
    have hi : s.i d ≠ 0 := by
      rw [← show _ = s.i d from congrArg Prod.snd h]
      exact Units.ne_zero _
    simpa using hi
  simp only [h,Prod.map_apply,Function.comp_apply,s.base] at esc
  have irr := esc.root (by simpa using hd)
  have sep : b^2 + 4 * -d ≠ 0 := by
    intro he
    apply irr (t.i (b/2))
    rw [← map_pow,← map_neg,← map_mul,← map_add]
    congr 1
    linear_combination - he / 4
  rw [← map_neg] at irr
  refine ⟨⟨⟨-d,b,isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hd),isUnit_iff_ne_zero.mpr sep⟩,irr⟩,?_⟩
  rw [Tagged,h,traceDet_map,Reed.traceDet_mat]
  simp

theorem lower {q δ} (h : s.Tagged q δ) : δ.c ≠ 0 := by
  intro h0
  have hc (j) : (bfold (GL2.map s.σ) j δ).c = 0 := by
    induction j with
    | zero => rw [bfold_zero,one_c]
    | succ j ih => rw [bfold_succ,mul_c,ih,iterate_glmap,map_c,h0,map_zero,mul_zero,zero_mul,add_zero]
  rw [Tagged,traceDet_map,Reed.traceDet_mat,Prod.map_apply,map_neg,
    traceDet,Prod.mk.injEq,val_det,hc] at h
  apply q.irreducible (s.j (bfold (GL2.map s.σ) s.n δ).a)
  rw [← s.base,← s.base,← map_pow,← map_mul,← map_add,← h.1,← neg_neg (s.i q.p.a),← h.2]
  congr 1
  ring

/-- Lattice action. -/
def wind (r h : Latch K) : Latch K := (whirl s.σ r.1 h.1,r.2)

theorem sight_wall (r h : Latch K) (x : G) :
    s.sight a r (wall K a h * x) = s.sight a (s.wind r h) x := by
  rw [sight,sight,whirl_mul]
  congr 1
  change (_ : G)⁻¹ * _ * Ade.mapG s.σ _ = _
  rw [map_wall,← map_inv,← map_mul,← map_mul]
  congr 1
  refine Prod.ext rfl ?_
  simp only [Prod.snd_mul,Prod.snd_inv,wind]
  rw [mul_right_comm,inv_mul_cancel,one_mul]

def orbit (δ : GL2 K) (x : G) : G := whirl (Ade.map s.σ) (Ade.diagG δ) x

theorem sight_one (δ) (x) : s.sight a (δ,1) x = s.orbit δ x := by
  rw [sight,wall_main,orbit]

theorem sight_boom (δ m) (x) : s.sight a (δ,m) x = boom K a m * s.orbit δ x := by
  rw [sight,wall_eq,orbit,whirl,whirl,← mul_assoc x⁻¹,← (boom_comm a m x⁻¹).eq]
  simp only [mul_assoc]

end Side

abbrev Label (t : Flight F E) := Token t × Step

abbrev Mast (q : Token t) := q.p.torus × Step

namespace Side

variable (s : Side t K)

def Flag (l : Label t) (r : Latch K) : Prop := s.Tagged l.1 r.1 ∧ r.2 = l.2

theorem flag_unique {l l' r} (h : s.Flag l r) (h' : s.Flag l' r) :
    l = l' := Prod.ext (s.tagged_unique h.1 h'.1) (h.2.symm.trans h'.2)

theorem flag_escapes {a r x} (esc : Escapes (s.cast (s.sight a r x))) :
    ∃ l, s.Flag l r := by
  obtain ⟨q,h⟩ := s.tag_of_escapes a r x esc
  exact ⟨(q,_),h,rfl⟩

theorem flag_wind (l r h) : s.Flag l (s.wind r h) ↔ s.Flag l r :=
  and_congr_left' (s.tagged_whirl ..)

def sling (q : Token t) : Mast q →* Latch K :=
  (q.p.inc s.i).prodMap (MonoidHom.id _)

theorem sling_injective (q) : Function.Injective (s.sling q) := by
  intro x y h
  exact Prod.ext (Subtype.ext (GL2.map_injective s.i s.i.injective (congrArg Prod.fst h)))
    (show (s.sling q x).2 = (s.sling q y).2 from congrArg Prod.snd h)

def line (a : ℝ) (q : Token t) : Mast q →* G :=
  (wall K a).comp (s.sling q)

variable {q δ} (sol : s.Solves q δ)
include sol

theorem flag_fiber (m r) :
    s.Flag (q,m) r ↔ ∃ h, s.wind (δ,m) h = r := by
  rw [Flag, s.tagged_fiber sol]
  constructor
  · rintro ⟨⟨g,e⟩,h⟩
    exact ⟨(g,1),Prod.ext e h.symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨_,rfl⟩,rfl⟩

theorem line_fiber (m h h') :
    s.wind (δ,m) h = s.wind (δ,m) h' ↔ ∃ z, s.sling q z * h = h' := by
  simp only [wind,Prod.mk.injEq,and_true]
  rw [s.sail.stabilizer sol]
  constructor
  · rintro ⟨x,e⟩
    exact ⟨(x,h'.2/h.2),Prod.ext e (div_mul_cancel ..)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.1,rfl⟩

theorem stab (a z x) : s.orbit δ (s.line a q z * x) = s.orbit δ x := by
  rw [← s.sight_one a,line,MonoidHom.comp_apply,sight_wall,
    ← (s.line_fiber sol 1 1 (s.sling q z)).mpr ⟨z,mul_one _⟩]
  simp only [wind,Prod.fst_one,whirl_one,sight_one]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
