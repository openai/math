module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Cabin
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Double

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} {X Y Z : Cabin P}

def lock (X Y : Cabin P) := P.lat (X.code * Y.code)

def slit (X Y : Cabin P) := P.cut X.code Y.code

def polar (X Y : Cabin P) := P.focusOn X.code Y.code

def SplitJoint (X Y : Cabin P) := P.Fork X.code Y.code

lemma lock_swap (X Y : Cabin P) : X.lock Y = Y.lock X := by
  rw [lock,lock,mul_comm]

lemma lock_off (x : X.m = 0) (y : Y.m = 0) : X.lock Y = ⊤ := by
  rw [lock,X.code_off x,Y.code_off y,mul_one,P.lat_one]

lemma lat_off (x : X.m = 0) : X.lat = ⊤ := by rw [lat,X.code_off x,P.lat_one]

lemma slit_off (x : X.m = 0) (Y : Cabin P) : X.slit Y = ⊤ :=
  X.top_off x (P.on_cut ..)

lemma split_off (x : X.m = 0) (y : Y.m = 0) : X.SplitJoint Y := by
  rw [SplitJoint,X.code_off x,Y.code_off y]
  exact ⟨P.clean_one,P.clean_one, ⟨1,0,by simp⟩⟩

lemma split_of (h : X.j < Y.j) : X.SplitJoint Y :=
  (P.fork_X h.ne).powers _ _

variable [IsGalois ℚ K]


lemma lock_vol (h : X.j < Y.j) :
    rix (X.lock Y) (X.lat ⊓ Y.lat) = rix (P.pp^X.m ◉ Y.lat) Y.lat := by
  have f : P.Fork X.code Y.code := split_of h
  refine f.rix_double.trans ?_
  rw [lat,← P.cut_shift _ (P.pp_pow _),P.rix_cut f.right,code,code,
    (P.X_X h.ne).mult_powers,(P.X_pi _).mult_powers,
    P.mult_X_X h,P.mult_X_pi,mul_comm X.m]

variable {d : ℕ}

lemma slits_u (h : X.j < Y.j) (l : P.e Y.j * (X.m + Y.m) ≤ d) :
    P.uu^d ◉ X.lat ≤ X.slit Y ∧ P.uu^d ◉ Y.lat ≤ Y.slit X := by
  have s : P.U^d ∈ box X.code Y.code := by
    refine Ideal.mem_of_dvd _ (pow_dvd_pow _ l) ?_
    rw [pow_mul]
    exact box_pow (by rw [P.box_lo h]; exact box_right _ _) (Nat.le_succ _)
  rw [lat,lat,← P.cut_shift _ (P.uu_pow d),← P.cut_shift _ (P.uu_pow d)]
  exact ⟨P.cut_order s,P.cut_order (by rwa [box_comm])⟩

omit [IsGalois ℚ K] in
lemma room_left {e m n : ℕ} (p : 0 < e) (l : d + e*m ≤ e*n) :
    ∃ k, d ≤ e*k ∧ m+k ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le
    (le_of_mul_le_mul_left (le_add_self.trans l) p)
  rw [mul_add] at l
  exact ⟨k, by omega⟩

lemma box_below (h : X.j < Y.j) (l : d + P.e Y.j * X.m ≤ P.e Y.j * Y.m) :
    Y.code ∈ box X.code (P.U^d) := by
  obtain ⟨k,dk,mk⟩ := room_left (P.e_pos _) l
  refine box_mono dvd_rfl (pow_dvd_pow _ dk) ?_
  rw [pow_mul]
  exact box_pow (by rw [← P.box_lo h]; exact box_right _ _) (mk.trans (Nat.le_succ _))

lemma slit_lo (h : X.j < Y.j) (l : d + P.e Y.j * X.m ≤ P.e Y.j * Y.m) :
    X.slit Y ≤ P.uu^d ◉ X.lat := by
  rw [lat,← P.cut_shift _ (P.uu_pow d)]
  exact P.cut_order (box_below h l)

/-- Restricting to the outer layer improves low cut bound. -/
lemma slit_layer (h : X.j < Y.j) (i : Z.j = X.j) (m : Z.m ≤ X.m)
    (l : d + P.e Y.j * (X.m - Z.m) ≤ P.e Y.j * Y.m) :
    X.slit Y ⊓ Z.ghost ≤ P.uu^d ◉ X.lat := by
  let D : Cabin P := ⟨X.j,X.m - Z.m⟩
  have mz : X.code = Z.code * D.code := by simp [code,D,i,← pow_add,m]
  have bz : Z.code * Y.code ∈ box X.code (P.U^d) := by
    rw [mz,box_comm]
    exact mul_box Z.code (by rw [box_comm]; exact box_below (X := D) h l)
  rw [lat,← P.cut_shift _ (P.uu_pow d)]
  refine le_trans ?_ (P.cut_order bz)
  have f : P.Fork Z.code Y.code := split_of (by rwa [i])
  rintro a ⟨xa,za⟩
  obtain ⟨t,e⟩ := P.mem_cut.mp xa
  have dv := P.atX_mono (show Z.code ∣ X.code by rw [mz]; exact dvd_mul_right ..) e.symm
  rw [P.mem_I.mp za, map_mul,P.atX_zero] at dv
  obtain ⟨t,rfl⟩ := (P.atX_ι_zero f.left).mp
    (P.atX_zero.mpr (f.cop.dvd_of_dvd_mul_left dv))
  exact P.mem_cut.mpr ⟨t,by rw [mul_comm Z.code, mul_assoc,e]⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
