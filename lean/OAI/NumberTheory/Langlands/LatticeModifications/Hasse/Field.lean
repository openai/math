module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Iterate
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig.Stable

/-!
# Uniqueness and semicontinuity step over fields
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair

open AG Lat
variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}

namespace Graph
variable {s t : Sig b n}

section

variable {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
  {x : Pair p D n A} (g : x.Graph s)

lemma le_R (i) : shrinkBy 1 x.M ≤ g.R i :=
  g.R_bot.ge.trans (g.R_mono bot_le)

lemma R_le (i) : g.R i ≤ x.M := (g.R_mono le_top).trans g.R_top.le

lemma C_anti (i) : Antitone (g.C i) :=
  Fin.antitone_iff_succ_le.mpr fun j => (g.C_step i j).le

lemma C_le_R (i j) : g.C i j ≤ g.R i :=
  (g.C_anti i (Fin.zero_le _)).trans (g.C_zero i).le

end

variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  {x : Pair p D n K}
  (g : x.Graph s)

lemma score (w) (i) :
    (s.score w i : ℤ) = (g.R (s.run w)).mass - (g.C (s.run w) i).mass := by
  induction i using Fin.induction with
  | zero => simp [C_zero]
  | succ j ih =>
    rw [Sig.score_succ,Nat.cast_add,ih]
    change _ + (s.rank (s.run (j::w)) : ℤ) = _
    rw [Sig.run_cons, ← (g.C_step _ _).mass]
    omega

include g in
lemma total (i) :
    ((∑ j, s.rank (s.go i j) : ℕ) : ℤ) =
      (g.R i).mass - (x.rail b (Fin.last _)).mass := by
  obtain ⟨w,rfl⟩ := s.run_surjective i
  rw [← g.C_last (s.run w),← score,Sig.score]
  simp only [← Sig.run_cons,Fin.val_last,Fin.is_lt, Finset.filter_true]
  rfl

variable {g}

namespace Full
variable (hg : g.Full)
include hg

lemma U (i j) : g.U i j = g.C i j.castSucc ⊔ x.rail b j.succ := by
  apply Lat.ext
  rw [Lat.sub_sup]
  exact hg i j

lemma C_succ (i) (j : Fin (2*b)) :
    g.C i j.succ = g.C i j.castSucc ⊓ x.rail b j.succ := by
  apply eq_of_le_mass
  · exact le_inf (g.C_step i j).le (g.C_le ..)
  have := mass_modular (g.C i j.castSucc) (x.rail b j.succ)
  rw [← hg.U] at this
  have := (g.U_step i j).mass
  have := (g.C_step i j).mass
  omega

lemma C (i j) : g.C i j = x.meet (g.R i) j := by
  induction j using Fin.induction with
  | zero =>
    rw [meet,← g.C_zero,inf_of_le_left (g.C_le ..)]
  | succ j ih => rw [hg.C_succ,ih,meet_inf]

lemma go (i j) : g.R (s.go i j) = x.out (g.R i) j := by
  rw [← lower_lift (x:=x) j (g.R _)]
  change x.lower j (g.U _ _) = _
  rw [hg.U,hg.C]
  rfl

lemma stable : s.Stable where
  block i k := by
    intro j l hj
    change s.rank (s.go i j) ≤ s.rank (s.go k l)
    apply Int.ofNat_le.mp
    rw [← (g.R_step _).mass, ← (g.R_step _).mass, hg.go, hg.go]
    exact sub_le_sub (mass_mono (x.out_block _ _ _ (g.R_le _) (g.le_R _) hj)) le_rfl
  mass i := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, g.total, g.total, ← (g.R_step i).mass,g.R_bot]
    omega

variable (g' : x.Graph t)

lemma read {w}
    (e : g.R (s.run w) = g'.R (t.run w)) (j) :
    g'.C (t.run w) j ≤ g.C (s.run w) j := by
  rw [hg.C,e]
  exact le_inf (g'.C_le_R ..) (g'.C_le ..)

lemma read_eq {w} (e : g.R (s.run w) = g'.R (t.run w))
    {j} (h : s.score w j = t.score w j) :
    g.C (s.run w) j = g'.C (t.run w) j := by
  symm
  apply eq_of_le_mass (hg.read g' e j)
  have := g.score w j
  rw [e,h,g'.score] at this
  omega

lemma agree (w : Word b) (h : s.Agree t w.length) :
    g.R (s.run w) = g'.R (t.run w) := by
  induction w with
  | nil => simp only [Sig.run_nil,R_top]
  | cons j w ih =>
    have e := ih (h.weaken (by simp))
    have ec := hg.read_eq g' e (Sig.agree_succ.mp h w le_rfl j.castSucc)
    rw [hg.C] at ec
    apply eq_of_le_mass
    · rw [Sig.run_cons,Sig.run_cons,hg.go]
      exact x.out_le _ _ (g'.le_R _) (ec.le.trans (g'.enter ..))
    · have eq : s.rank (s.run (j::w)) = t.rank (t.run (j::w)) := h _ le_rfl
      have := (g.R_step (s.run (j::w))).mass
      rw [eq,← (g'.R_step _).mass] at this
      omega

include g' in
lemma order : s ≤ t := by
  intro w h j
  have e := hg.agree g' w h
  apply Int.ofNat_le.mp
  rw [g.score,g'.score,e]
  exact sub_le_sub le_rfl (mass_mono (hg.read g' e j))

lemma eq (g' : x.Graph s) : g = g' := by
  have hr w := hg.agree g' w (fun _ _ => rfl)
  apply Graph.ext
  · exact funext (s.run_surjective.forall.mpr hr)
  · funext i j
    obtain ⟨w,rfl⟩ := s.run_surjective i
    exact hg.read_eq g' (hr _) rfl

end Full
end Graph

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG Pair Lat
variable {b n : ℕ}

namespace Sig

/-- Mass of M relative to N. -/
def index (s : Sig b n) : ℤ := (s.score [] (Fin.last _):ℤ) - b * (n:ℤ)

/-- Colength M / (M ∩ p^a N). -/
def left (s : Sig b n) (a : ℤ) : ℤ :=
  if a < -(b:ℤ) then 0
  else if h : a ≤ (b:ℤ) then
    (s.score [] ⟨(a + b).toNat, by omega⟩ : ℤ)
  else s.index + a * n

/-- Colength p^a N / (M ∩ p^a N). -/
def right (s : Sig b n) (a : ℤ) : ℤ :=
  s.left a - s.index - a*n

/-- Signature distance test: p^a M ≤ N and p^a N ≤ M. -/
def Near (s : Sig b n) (a : ℕ) : Prop :=
  s.left (-(a:ℤ)) = 0 ∧ s.right a = 0

/-- Lower score bound (using mass relative to N). -/
def floor (s : Sig b n) (w : Word b) (i : Fin (2*b+1)) : ℤ :=
  max 0 ((s.dim w:ℤ) - n + s.index + ((i.val:ℤ) - b)*n)

/-- Floor condition. -/
def High (s : Sig b n) : Prop :=
  ∀ w i, s.floor w i ≤ s.score w i

def Terminal (s : Sig b n) : Prop :=
  s.index = 0 ∧ ∀ w i, s.floor w i = s.score w i

variable {s t : Sig b n}

lemma Terminal.le (hs : s.Terminal) (ht : t.High) (hz : t.index = 0) : s ≤ t := by
  intro w e i
  apply Int.ofNat_le.mp
  rw [← hs.2]
  apply le_trans _ (ht w i)
  rw [floor,floor,hs.1,hz,e w le_rfl]

lemma Terminal.high (hs : s.Terminal) : s.High := fun w i => (hs.2 w i).le

lemma Terminal.unique (hs : s.Terminal) (ht : t.Terminal) : s = t :=
  le_antisymm (hs.le ht.high ht.1) (ht.le hs.high hs.1)

def mid (b : ℕ) : Fin (2*b+1) := ⟨b, by omega⟩

lemma Terminal.zero (hs : s.Terminal) : s.score [] (mid b) = 0 := by
  apply Int.ofNat_inj.mp
  rw [← hs.2,floor,s.nil,hs.1]
  simp [mid]

end Sig

namespace Pair.HasSig

variable {p : ℕ} [Fact p.Prime] {D : ℕ}
  {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  {x : Pair p D n K} {s : Sig b n} (hs : x.HasSig s)
include hs

lemma index : s.index = x.M.mass - x.N.mass := by
  have he : ((Fin.last (2*b)).val:ℤ) - b = b := by simp; omega
  rw [Sig.index,hs.choose.score,Sig.run_nil,hs.choose.R_top,hs.choose.C_last,
    rail,mass_shrink,he]
  omega

lemma score (i) :
    (s.score [] i : ℤ) = x.M.mass - (x.M ⊓ x.rail b i).mass := by
  rw [hs.choose.score,hs.choose_spec.C,Sig.run_nil,hs.choose.R_top]; rfl

lemma left (a : ℤ) :
    s.left a = x.M.mass - (x.M ⊓ shrinkBy a x.N).mass := by
  rw [Sig.left]
  split
  · have he : x.M ≤ x.rail b 0 :=
      hs.choose.R_top.ge.trans ((hs.choose.C_zero _).ge.trans (hs.choose.C_le ..))
    have he' : x.M ≤ shrinkBy a x.N := he.trans (shrinkBy_anti _ (by simp; omega))
    rw [inf_of_le_left he',sub_self]
  split
  · rw [hs.score,rail]
    simp only
    rw [show ((a+b).toNat:ℤ) - b = a by omega]
  · have he : x.rail b (Fin.last _) ≤ x.M :=
      ((hs.choose.C_last ⊤).ge.trans (hs.choose.C_le_R ..)).trans hs.choose.R_top.le
    have he' : shrinkBy a x.N ≤ x.M :=
      (shrinkBy_anti _ (by simp; omega)).trans he
    rw [hs.index,inf_of_le_right he',mass_shrink]
    omega

lemma right (a : ℤ) :
    s.right a = (shrinkBy a x.N).mass - (x.M ⊓ shrinkBy a x.N).mass := by
  rw [Sig.right,hs.index,hs.left,mass_shrink]; omega

lemma left_zero (a : ℤ) : s.left a = 0 ↔ x.M ≤ shrinkBy a x.N := by
  rw [hs.left,sub_eq_zero]
  exact ⟨fun e => (eq_of_le_mass inf_le_left e.le).ge.trans inf_le_right,
    fun h => by rw [inf_of_le_left h]⟩

lemma right_zero (a : ℤ) : s.right a = 0 ↔ shrinkBy a x.N ≤ x.M := by
  rw [hs.right,sub_eq_zero]
  exact ⟨fun e => (eq_of_le_mass inf_le_right e.le).ge.trans inf_le_left,
    fun h => by rw [inf_of_le_right h]⟩

lemma near (a : ℕ) : s.Near a ↔ Within a x.M x.N := by
  rw [Sig.Near, hs.left_zero, hs.right_zero, ← shrinkBy_le_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

lemma floor (g : x.Graph s) (w i) :
    s.floor w i = max 0 ((g.R (s.run w)).mass - (x.rail b i).mass) := by
  have e : s.dim w = s.rank (s.run w) := rfl
  rw [Sig.floor,e,← (g.R_step _).mass,mass_shrink,one_mul,hs.index,rail,mass_shrink]
  omega

lemma high : s.High := by
  intro w i
  rw [hs.floor hs.choose]
  apply max_le (Int.natCast_nonneg _)
  rw [hs.choose.score]
  exact sub_le_sub le_rfl (mass_mono (hs.choose.C_le ..))

lemma terminal (e : x.N = x.M) : s.Terminal := by
  refine ⟨by rw [hs.index,e,sub_self], fun w i => (hs.high ..).antisymm ?_⟩
  obtain ⟨g,hg⟩ := hs
  rw [floor (hs:=⟨g,hg⟩) g,g.score,hg.C,meet,rail,e]
  by_cases h : i.val ≤ b
  · have h' : g.R (s.run w) ≤ shrinkBy ((i.val:ℤ)-b) x.M :=
      (g.R_le _).trans ((shrinkBy_zero _).ge.trans (shrinkBy_anti _ (by omega)))
    rw [inf_of_le_left h',sub_self]
    exact le_max_left ..
  · have h' : shrinkBy ((i.val:ℤ)-b) x.M ≤ g.R (s.run w) :=
      (shrinkBy_anti _ (by omega)).trans (g.le_R _)
    rw [inf_of_le_right h']
    exact le_max_right ..

lemma terminal_test (hi : s.index = 0) (hz : s.score [] (Sig.mid b) = 0) :
    x.N = x.M := by
  rw [hs.index] at hi
  have := hs.score (Sig.mid b)
  rw [hz,rail] at this
  simp only [Sig.mid,sub_self,shrinkBy_zero] at this
  have e : x.M ⊓ x.N = x.M := eq_of_le_mass inf_le_left (by omega)
  exact (eq_of_le_mass (e.ge.trans inf_le_right) (by omega)).symm

lemma terminal_iff : s.Terminal ↔ x.N = x.M :=
  ⟨fun h => hs.terminal_test h.1 h.zero, hs.terminal⟩

end Pair.HasSig
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
