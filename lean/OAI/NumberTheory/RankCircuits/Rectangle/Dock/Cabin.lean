module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mode
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Ratio
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Conduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

structure Cabin (_ : WPrism v J) where
  j : Shift J
  m : ℕ

namespace Cabin
variable {P} (X : Cabin P)


def code := P.X X.j ^ X.m

def beta := P.B X.j X.m

def ghost := P.I X.code

def lat := P.lat X.code
def sep := P.sep X.j X.m
def ratio := P.ratio X.j X.m

def rack (i : Fin 3) := if i = 0 then X.lat else if i = 1 then X.sep else X.ratio

def berth (a : Gauge) := P.pp ^ a.shift ◉ X.rack a.shape

lemma rack_mono : Monotone X.rack := by
  intro i j h
  rcases h.eq_or_lt with rfl|l
  · exact le_rfl
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact P.lat_sep ..
  · exact (P.lat_sep ..).trans (P.sep_ratio ..)
  · exact P.sep_ratio ..


lemma on (i) : P.On X.code (X.rack i) :=
  (P.on_lat X.code).mono (X.rack_mono (Fin.zero_le _))

lemma on_berth (a) : P.On X.code (X.berth a) :=
  (X.on _).shift _

lemma ghost_shift (u) : u ◉ X.ghost = X.ghost := P.I_shift ..

lemma berth_zero (i) : X.berth ⟨i,0⟩ = X.rack i := by simp [berth,shift_one]

lemma berth_twist (a : Gauge) (e : ℤ) :
    X.berth ⟨a.shape,a.shift + e⟩ = P.pp ^ e ◉ X.berth a := by
  rw [add_comm]; simp [berth,zpow_add,shift_mul]

lemma scale_sep {x} (hx : x ∈ X.sep) {i : Fin 3} (h : 1 ≤ i) :
    x ⊡ X.rack i ≤ X.rack i := by
  rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
  · exact P.sep_scale _ _ hx
  · exact P.ratio_scale _ _ hx


lemma code_off (h : X.m = 0) : X.code = 1 := by simp [code,h]

lemma ghost_off (h : X.m = 0) : X.ghost = ⊤ := by
  rw [ghost,X.code_off h]
  ext
  simp [mem_I,atX_zero]

lemma top_off {L} (h : X.m = 0) (k : X.ghost ≤ L) : L = ⊤ :=
  top_unique (by rwa [← X.ghost_off h])

def Part (Y : Cabin P) := X.m = 0 ∨ X.j = Y.j ∧ X.m ≤ Y.m

variable {X} {Y : Cabin P}

lemma Part.code (h : X.Part Y) : X.code ∣ Y.code := by
  rcases h with l|⟨e,l⟩
  · rw [X.code_off l]; exact one_dvd _
  · unfold Cabin.code; rw [e]; exact pow_dvd_pow _ l

lemma Part.beta (h : X.Part Y) (σ) : X.beta σ ∣ Y.beta σ := by
  unfold Cabin.beta
  rcases h with l|⟨e,l⟩
  · simp [B,l]
  · rw [e]; exact pow_dvd_pow _ l

lemma Part.ghost (h : X.Part Y) : Y.ghost ≤ X.ghost := P.I_mono h.code

lemma Part.rack (h : X.Part Y) (i) :
    Y.rack i ⊔ X.ghost = X.rack i := by
  rcases h with l|⟨e,l⟩
  · rw [X.top_off l (X.on i),X.ghost_off l,sup_top_eq]
  simp only [Cabin.rack,lat,sep,ratio,Cabin.ghost,Cabin.code,e]
  split
  · exact P.lat_pad (pow_dvd_pow _ l)
  split
  · exact P.sep_pad _ _ l
  · exact P.ratio_pad _ _ l


lemma Part.berth (h : X.Part Y) (a) :
    Y.berth a ⊔ X.ghost = X.berth a := by
  rw [Cabin.berth,Cabin.berth,← h.rack,shift_sup,X.ghost_shift]

end Cabin
end OAI.NumberTheory.RankCircuits.Square
