module
public import OAI.NumberTheory.RankCircuits.DeskTheory.API

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

open Real
variable {p : Nat.Primes}

def ell (p : Nat.Primes) := log p.val

def rho (p : Nat.Primes) (j : ℤ) := (p.val : ℝ)^j

lemma prime_gt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt

lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (prime_gt p)

lemma rho_pos (p : Nat.Primes) (j) : 0 < rho p j := zpow_pos (prime_pos p) _

lemma rho_add (p : Nat.Primes) (i j) : rho p (i+j) = rho p i * rho p j :=
  zpow_add₀ (prime_pos p).ne' ..

lemma rho_one (p : Nat.Primes) : rho p 1 = p.val := zpow_one _

lemma rho_strict (p : Nat.Primes) : StrictMono (rho p) :=
  zpow_right_strictMono₀ (prime_gt p)

lemma rho_high (p : Nat.Primes) (b : ℝ) : ∃ j, b ≤ rho p j := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt b (prime_gt p)
  exact ⟨n, by simpa [rho] using h.le⟩

lemma ell_pos (p : Nat.Primes) : 0 < ell p := log_pos (prime_gt p)

def Slim (p : Nat.Primes) (I : Band) := I.b ≤ p.val * I.a

lemma slim_two (p : Nat.Primes) {I : Band} (h : I.b ≤ 2*I.a) : Slim p I :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) I.pos.le)

structure Mesh (p : Nat.Primes) where
  N : ℕ
  pos : 0 < N


namespace Mesh
variable (g : Mesh p)

abbrev Tile := Fin g.N

def δ := ell p / g.N

def step := exp g.δ

def err := g.step - 1

lemma npos : 0 < (g.N : ℝ) := by exact_mod_cast g.pos

lemma δ_pos : 0 < g.δ := div_pos (ell_pos _) g.npos

lemma δ_all : g.δ * g.N = ell p := div_mul_cancel₀ _ g.npos.ne'

lemma log_step : log g.step = g.δ := log_exp _

lemma step_pos : 0 < g.step := exp_pos _

lemma δ_err : g.δ ≤ g.err := le_sub_iff_add_le.mpr (add_one_le_exp _)

lemma err_pos : 0 < g.err := g.δ_pos.trans_le g.δ_err

lemma fine (p : Nat.Primes) {e : ℝ} (he : 0 < e) : ∃ g : Mesh p, g.err ≤ e := by
  have h : 0 < log (e+1) := log_pos (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (ell p / log (e+1))
  have pn := (div_pos (ell_pos p) h).trans hn
  refine ⟨⟨n, by exact_mod_cast pn⟩, sub_le_iff_le_add.mpr ?_⟩
  exact (le_log_iff_exp_le (by linarith)).mp ((div_le_iff₀ pn).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ h).mp hn).le))


def pt (z : ℤ) := exp (z*g.δ)

lemma pt_pos (z) : 0 < g.pt z := exp_pos _

lemma pt_strict : StrictMono g.pt :=
  fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) g.δ_pos)

lemma pt_zero : g.pt 0 = 1 := by simp [pt]

lemma pt_next (z) : g.pt (z+1) = g.step * g.pt z := by
  simp [pt,step,add_mul,exp_add,mul_comm]

lemma log_pt (z) : log (g.pt z) = z*g.δ := log_exp _

lemma pt_wrap (z j) : g.pt (z+g.N*j) = rho p j * g.pt z := by
  apply log_injOn_pos (g.pt_pos _) (mul_pos (rho_pos ..) (g.pt_pos _))
  rw [log_mul (rho_pos ..).ne' (g.pt_pos _).ne', g.log_pt,g.log_pt,rho,log_zpow,
    ← ell, ← g.δ_all]
  push_cast
  ring

lemma pt_N : g.pt g.N = p.val := by simpa [g.pt_zero, rho_one] using g.pt_wrap 0 1

def atom (z : ℤ) : Band :=
  ⟨g.pt z, g.pt (z+1), g.pt_pos _, g.pt_strict (by omega)⟩

lemma atom_wrap (z j) :
    g.atom (z+g.N*j) = (g.atom z).scale (rho p j) := by
  ext
  · rw [Band.a_scale _ (rho_pos ..)]
    exact g.pt_wrap ..
  · rw [Band.b_scale _ (rho_pos ..)]
    simp only [atom]; rw [add_right_comm, g.pt_wrap]

lemma atom_ell (z) : (g.atom z).ell = g.δ := by
  rw [Band.ell_eq]; simp [atom,g.log_pt,add_mul]


def code (i : g.Tile) (j : ℤ) : ℤ := i.val + g.N*j

lemma decode (z : ℤ) : ∃ i j, g.code i j = z := by
  have hn : 0 < (g.N : ℤ) := by exact_mod_cast g.pos
  have lo := Int.emod_nonneg z hn.ne'
  have hi := Int.emod_lt_of_pos z hn
  exact ⟨⟨(z % g.N).toNat, by omega⟩, z / g.N,
    by simpa [code,Int.toNat_of_nonneg lo] using Int.emod_add_mul_ediv z (g.N : ℤ)⟩

lemma code_mod (i : g.Tile) (j) : g.code i j % g.N = i.val := by
  rw [code, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]

def cell (i : g.Tile) := g.atom i.val

lemma cell_a (i) : 1 ≤ (g.cell i).a := g.pt_zero ▸ g.pt_strict.monotone (by positivity)

lemma cell_b (i) : (g.cell i).b ≤ p.val := by
  rw [← g.pt_N]; exact g.pt_strict.monotone (by omega)

lemma cell_step (i) : (g.cell i).b = g.step * (g.cell i).a := g.pt_next _

def layer (i : g.Tile) (j : ℤ) := (g.cell i).scale (rho p j)

lemma atom_code (i j) : g.atom (g.code i j) = g.layer i j := g.atom_wrap ..

end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
