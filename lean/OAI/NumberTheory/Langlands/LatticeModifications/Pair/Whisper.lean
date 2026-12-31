module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PairScalar
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Single-program reading of the pairing

The bill is expressed on *differences* of powered charges by definition.
Here we show that it simultaneously computes all the double-program
limits individually: the program obtained by cutting everything out
is a valid program with zero reading.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t} {bank : Bank S}
  {χ : b.cat → ℝ} {ψ : c.cat → ℝ}

namespace Run

-- As in ../../Ac/Quiver/Presentation.
def noneAF {C D : Ac.{0}} : AF C D where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero _).symm
  map_seq _ _ := by simp
  map_add _ _ := by simp

/-- Silence any run, keeping its score. -/
def hush (r : Run x) : Run x where
  p := ⟨r.p.bat,⊤⟩
  env := r.env
  cable := {
    loc := r.cable.loc
    raw := r.cable.raw
    bridge := r.cable.bridge
    mu := noneAF
    d := 0
  }

lemma Sound.hush {r : Run x} (h : r.Sound χ) : r.hush.Sound 0 where
  charge := by intro _ _ _ _; simp
  charge_bound X := by simpa using x.price.mass_nonneg X
  battery := h.battery
  loc := h.loc
  raw := h.raw
  cohom := by
    intro _ _ _ _ _ _ y
    change (0 : Mor (0:r.env) (0:r.env)) y = 0 ↔ ∃ z, (0 : Mor (0:r.env) (0:r.env)) z = y
    erw [Mor.zero_apply]
    exact iff_of_true rfl ⟨y, by erw [← Mor.aid_zero, Mor.aid_apply]⟩
  bound X := ((len r.env).zero.le.trans
    (mul_nonneg (by norm_num) (x.price.mass_nonneg X)))
  value _ := (len r.env).zero.symm
  defect {X} _ := by
    refine ((len _).epic_le (Sb.proj_epic _)).trans ((len r.env).zero.le.trans ?_)
    exact Finset.sum_nonneg fun _ _ => (len _).nonneg _
  kernel v := by
    have z : r.hush.cable.send v = 0 := by
      simp [Cable.send, Run.hush]; rfl
    rw [z, Mor.ker_zero, show r.hush.p.cut = ⊤ from rfl, AF.sub_top, AF.sub_top]
  amplify U hb := h.amplify U hb

end Run

public theorem Powered.hush (h : Powered bank x χ) : Powered bank x 0 := by
  intro q hq
  obtain ⟨r,hr,e⟩ := h q hq
  exact ⟨r.hush,hr.hush,e⟩

public theorem Powered.quotes (h : Powered bank x χ) : Quotes bank x χ 1 :=
  ⟨zero_le_one,χ,0,h,h.hush,by simp⟩

lemma Pad.read_hush (d : Pad x y) (r : Run x) (q : Run y) :
    d.read r.hush q = 0 := by
  rw [Pad.read, Program.read, Program.after, show r.hush.p.cut = ⊤ from rfl, AF.sub_top, sup_top_eq]
  have zero (X : S) : len S (⊤ : Sb X).quot = 0 := by
    simpa using (len S).sb_add_quot (⊤ : Sb X)
  exact zero _


def whisper {r : Run x} (h : r.Sound χ) : Chord x :=
  ⟨⟨_,_,h⟩,⟨_,_,h.hush⟩⟩

namespace Session

variable {g : Session x y} {r r' : Run x} {q : Run y}

@[expose] public def Keeps (g : Session x y) (r : Run x) : Prop :=
  ∀ n, (g.pad n).Tracks r (g.err n)

lemma valid (hr : r.Sound χ) (tr : g.Keeps r) : (whisper hr).Valid g χ 1 :=
  ⟨tr,tr,zero_le_one,by simp [whisper]⟩

public lemma Good.keeps (h : g.Good) (power : Powered g.bank x χ) :
    ∃ r : Run x, r.Sound χ ∧ g.Keeps r := by
  obtain ⟨a,c,a'⟩ := h.reserve
  obtain ⟨r,hr,tr⟩ := power a c
  exact ⟨r,hr,a' _ tr⟩

variable [TensorMeasured S]

lemma loud (hr : r.Sound χ) (hq : q.Sound ψ) (d : Pad x y) :
    d.bracket 1 1 (whisper hr) (whisper hq) = d.read r q := by
  have : d.read r q.hush = 0 := by rw [d.read_swap, Pad.read_hush]
  simp [Pad.bracket, whisper, Pad.read_hush, this]

public lemma Good.read_tendsto [QuantAPI] (h : g.Good)
    (hr : r.Sound χ) (tr : g.Keeps r)
    (hq : q.Sound ψ) (tq : g.swap.Keeps q) :
    Tendsto (fun n => (g.pad n).read r q) atTop (𝓝 (g.pair χ ψ)) := by
  simpa only [loud] using h.bracket_pair (valid hr tr) (valid hq tq)

variable {M N : ℝ}

lemma compare (h : g.Good) (m : Works s t M) {n : ℕ}
    (hr : r.Sound χ) (hr' : r'.Sound χ) (hq : q.Sound ψ)
    (tr : (g.pad n).Tracks r (g.err n)) (tr' : (g.pad n).Tracks r' (g.err n))
    (tq : (g.pad n).swap.Tracks q (g.err n)) :
    |(g.pad n).read r q - (g.pad n).read r' q| ≤ 2*M*g.err n := by
  obtain ⟨u,hu⟩ := h.requests n
  have es := m.2 h.left h.right
  rw [two_mul,add_mul]
  refine (abs_sub_le _ (χ ((g.pad n).listen u q hq)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact es.playback _ _ _ hq hr (h.ok n).toDuplex tr tq hu
  exact es.playback _ _ _ hq hr' (h.ok n).toDuplex tr' tq hu

lemma single [QuantAPI] (h : g.Good) (m : Works s t M) (k : Works t s N)
    (l : Powered g.bank x χ) (p : Powered g.bank y ψ)
    (hr : r.Sound χ) (hq : q.Sound ψ) (n)
    (tr : (g.pad n).Tracks r (g.err n)) (tq : (g.pad n).swap.Tracks q (g.err n)) :
    |(g.pad n).read r q - g.pair χ ψ| ≤ (6*M+2*N)*g.err n := by
  obtain ⟨r',hr',tr'⟩ := h.keeps l
  obtain ⟨q',hq',tq'⟩ := h.swap.keeps p
  have a := compare h m hr hr' hq tr (tr' n) tq
  have b : |(g.pad n).read r' q - (g.pad n).read r' q'| ≤ 2*N*g.err n := by
    rw [(g.pad n).read_swap,(g.pad n).read_swap]
    apply compare h.swap k hq hq' hr' (n := n) tq (tq' n)
    simpa [swap] using tr' n
  have c := h.error m (valid hr' tr') (valid hq' tq') n
  rw [loud] at c
  refine (abs_sub_le _ ((g.pad n).read r' q') _).trans ?_
  refine (add_le_add ((abs_sub_le _ _ _).trans (add_le_add a b)) c).trans ?_
  exact le_of_eq (by ring)

end Session

namespace Deal

universe u v

variable [TensorMeasured S] {X : Hall.{u} S} {Y : Hall.{v} S}
  {L : Type} [GeneralizedBooleanAlgebra L] {d : Deal X Y L}
  {g : Booth X} {h : Booth Y} {χ : X.cat → ℝ} {ψ : Y.cat → ℝ}

/-- Uniform reading statement on a Hall pair satisfying the Accounts theorem.
The error is the *Deal error* (aggregate mask deficit); in particular along
any Fine sequence it tends to zero. Both programs are single runs, not
differences. They may be chosen simultaneously along the sequence (or
even varying by partition).

* Obtain Accounts on issued pairs as usual.
* Use Accounts.law, Law.refine to choose a Fine sequence (even starting
  afresh at any specified partition); Accounts.law, Law.session to get
  session Good; Session.Good.keeps to choose runs (both orientations).
* Hence recovers the double quotient readout as ink (on real inputs).
-/
@[expose] public def Audible (d : Deal X Y L) (bank : Bank S)
    (g : Booth X) (h : Booth Y) : Prop :=
  ∃ C : ℝ, ∀ ⦃χ ψ⦄, Powered bank g.station χ → Powered bank h.station ψ →
    ∀ (Ω : L) (p : Finpartition Ω)
      (r : Run g.station) (q : Run h.station),
      r.Sound χ → q.Sound ψ →
      (d.pad g h p).Tracks r (d.error g h p) →
      (d.pad g h p).swap.Tracks q (d.error g h p) →
      |(d.pad g h p).read r q - d.bill bank Ω χ ψ| ≤ C * d.error g h p

public theorem Accounts.audible [QuantAPI] (a : d.Accounts bank)
    (hg : g.Good) (hh : h.Good) : d.Audible bank g h := by
  obtain ⟨M,m⟩ := QuantAPI.bound g.shape h.shape
  obtain ⟨N,k⟩ := QuantAPI.bound h.shape g.shape
  refine ⟨6*M+2*N,?_⟩
  intro χ ψ l p Ω w r q hr hq tr tq
  have l' : Quoted bank g χ := ⟨1,l.quotes⟩
  have p' : Quoted bank h ψ := ⟨1,p.quotes⟩
  have law := a.law g h hg hh
  obtain ⟨π,f,rfl⟩ := law.refine Ω w
  rw [(a.account Ω).eq hg hh l' p', ← law.value l' p' f]
  exact Session.single (law.session f) m k l p hr hq 0 tr tq

omit [TensorMeasured S] in
public theorem ink_real (d : Deal X Y L) (bank : Bank S) (Ω : L) :
    d.ink bank Ω (fun i => χ i) (fun j => ψ j) = (d.bill bank Ω χ ψ : ℂ) := by
  have z {J : Type} (a : J → ℝ) : ci (fun i => a i) = 0 := rfl
  apply Complex.ext
  · rw [ink, complex_re, z, map_zero]; simp; rfl
  · rw [ink, complex_im, z, z]; simp

omit [TensorMeasured S] in
public theorem Audible.tendsto (a : d.Audible bank g h)
    {Ω : L} {π : ℕ → Finpartition Ω} (f : d.Fine g h π)
    (l : Powered bank g.station χ) (p : Powered bank h.station ψ)
    {r : Run g.station} {q : Run h.station} (hr : r.Sound χ) (hq : q.Sound ψ)
    (tr : (d.session g h bank π).Keeps r) (tq : (d.session g h bank π).swap.Keeps q) :
    Tendsto (fun n => (d.pad g h (π n)).read r q) atTop
      (𝓝 (d.bill bank Ω χ ψ)) := by
  obtain ⟨C,b⟩ := a
  rw [tendsto_iff_dist_tendsto_zero]
  have z := f.2.const_mul C
  rw [mul_zero] at z
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) z
  rw [Real.dist_eq]
  exact b l p Ω _ r q hr hq (tr n) (tq n)

-- Clients of Keeps need Good.swap via PairScalar.

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
