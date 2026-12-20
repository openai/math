module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Draw
public import OAI.NumberTheory.RankCircuits.XL.Reef.Estuary
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Kummer
public import OAI.NumberTheory.RankCircuits.XL.North.Global

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

open Analytic Analytic.Radicals
variable {E : WeierstrassCurve ℚ} {P : Harbor E X} {N : ℕ}

abbrev headway := liftX.comp (constX.comp arch)

def Home (N) (P : Harbor E X) := P.x ∈ full N ∧ P.y ∈ full N

lemma home_exists (P : Harbor E X) : ∃ N : ℕ, 3 ≤ N ∧ Home N P := by
  obtain ⟨a,ha,hx⟩ := full_cover P.x
  obtain ⟨b,hb,hy⟩ := full_cover P.y
  exact ⟨a*b*3, Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb),
    full_mono (dvd_mul_of_dvd_left (dvd_mul_right a b) 3) hx, full_mono (dvd_mul_of_dvd_left (dvd_mul_left b a) 3) hy⟩

lemma full_fixed (s : Gal(Ω/↥(full N))) {x : X} (hx : x ∈ full N) :
    s (liftX x) = liftX x :=
  s.commutes ⟨x,hx⟩

lemma full_capture {U : Ω} (h : ∀ s : Gal(Ω/↥(full N)), s U = U) :
    ∃ x ∈ full N, liftX x = U := by
  obtain ⟨x,hx⟩ := North.of_gal_fixed _ h
  exact ⟨x,x.prop,hx⟩

abbrev peak : Harbor E X →+ Harbor E Ω := Pt.act liftX

lemma headway_fixed (s : Gal(Ω/↥(full N))) (z) :
    (s : Ω →+* Ω) (headway z) = headway z :=
  full_fixed s (constX_mem_full N (arch z))

lemma Home.fixed (h : Home N P) (s : Gal(Ω/↥(full N))) :
    Pt.act (s : Ω →+* Ω) (peak P) = peak P := by
  apply Pt.ext
  · rw [Pt.act_eq_zero]
  · rw [Pt.x_act,Pt.x_act]; exact full_fixed s h.1
  · rw [Pt.y_act,Pt.y_act]; exact full_fixed s h.2

variable [E.IsElliptic] [Geometry] {W : GRep p} {r : Realization E W}
variable {v : Lane p} {U U' : Ω} {x y : X}

def Tag (r : Realization E W) (P : Harbor E X) (k : ℕ) (v : Lane p) (x : X) :=
  ∃ U, Prize headway r (peak P) k v U ∧ liftX x = U ^ (p.val^k)

lemma Prize.cash (h : Prize headway r (peak P) k v U) (hp : Home N P) :
    ∃ x ∈ full N, liftX x = U ^ (p.val^k) :=
  full_capture (fun s => h.power (headway_fixed s) (hp.fixed s))

lemma Prize.split (h : Prize headway r (peak P) k v U) (h' : Prize headway r (peak P) k v U')
    (hp : Home N P) : ∃ z ∈ full N, liftX z = U/U' :=
  full_capture (fun s => h.ratio h' (headway_fixed s) (hp.fixed s))

lemma tag_exists (r : Realization E W) (P : Harbor E X) (k) (v) : ∃ x, Tag r P k v x := by
  obtain ⟨N,_,hp⟩ := home_exists P
  obtain ⟨U,hU⟩ := prize_exists headway r (peak P) k v
  obtain ⟨x,_,hx⟩ := hU.cash hp
  exact ⟨x,U,hU,hx⟩

namespace Tag

lemma horiz (h : Tag r P k v x) (hp : Home N P) : Horiz (full N) (p.val^k) x := by
  obtain ⟨U,hU,hx⟩ := h
  refine ⟨?_, (map_ne_zero liftX).mp (by rw [hx]; exact pow_ne_zero _ hU.ne),
    fun w hw => ?_⟩
  · obtain ⟨y,hy,he⟩ := hU.cash hp
    exact (liftX.injective (hx.trans he.symm)) ▸ hy
  · obtain ⟨K,inK,charK,j,d,hd,reflect⟩ :=
      Estuary.estuary (constX.comp arch) liftX w hw.nonarch (fun z => by
        by_cases hz : z = 0
        · rw [hz,map_zero,map_zero]; exact zero_le_one
        exact (hw.trivial _ ((map_ne_zero arch).mpr hz)).le)
    obtain ⟨W,a,hW,hWa,ha⟩ := draw headway r j d (peak P) k v hd
    obtain ⟨z,hz,he⟩ := hU.split hW hp
    refine ⟨z,hz, reflect _ (a^(p.val^k)) ?_ (pow_ne_zero _ ha)⟩
    rw [map_div₀,hx,map_pow,he,← div_pow,div_div_cancel₀ hU.ne]
    exact hWa.pow _

lemma mul (h : Tag r P k v x) {w} (h' : Tag r P k w y) : Tag r P k (v+w) (x*y) := by
  obtain ⟨_,h,hx⟩ := h; obtain ⟨_,h',hy⟩ := h'
  exact ⟨_,h.mul h',by rw [map_mul,hx,hy,mul_pow]⟩

lemma advance (h : Tag r P k v x) : Tag r P (k+1) (p.val • v) (x ^ p.val) := by
  obtain ⟨_,h,hx⟩ := h
  exact ⟨_,h.nextLevel,by rw [map_pow,hx,← pow_mul,pow_succ]⟩

lemma ratio (h : Tag r P k v x) (h' : Tag r P k v y) : ∃ z, z ^ (p.val^k) = x/y := by
  obtain ⟨_,h,hx⟩ := h; obtain ⟨_,h',hy⟩ := h'
  obtain ⟨_,_,hp⟩ := home_exists P
  obtain ⟨z,_,hz⟩ := h.split h' hp
  exact ⟨z,liftX.injective (by rw [map_pow,hz,map_div₀,hx,hy,div_pow])⟩

lemma transport (h : Tag r P k v x) (g : GQ) (s : X ≃+* X)
    (hs : ∀ z, s (constX (arch z)) = constX (arch (g z))) :
    Tag r (Pt.act s.toRingHom P) k (W.rho g *ᵥ v) (s x) := by
  obtain ⟨U,h,hx⟩ := h
  obtain ⟨a,ha⟩ := North.prolong_ring Ω s
  change ∀ x, a (liftX x) = liftX (s x) at ha
  have sq : peak (Pt.act s.toRingHom P) = Pt.act a.toRingHom (peak P) := by
    unfold peak
    rw [Pt.act_act,Pt.act_act,show a.toRingHom.comp liftX = liftX.comp s.toRingHom from RingHom.ext ha]
  refine ⟨a U, ?_, by rw [← ha,hx,map_pow]⟩
  rw [sq]
  exact h.transport g a (fun z => (ha _).trans (congrArg liftX (hs z)))
