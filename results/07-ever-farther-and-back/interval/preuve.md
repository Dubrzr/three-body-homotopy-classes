# Trois masses égales, rotation nulle : excursions prescrites et mouvements oscillatoires

## 1. L'énoncé

Problème plan des trois corps, loi de Newton, G = 1, masses 1, 1, 1, centre de masse fixe, moment cinétique L = 0, énergie E = −1. Un **alignement** est un instant où les trois corps sont sur une droite ; on note le numéro de celui du milieu.

**Théorème.** Il existe un entier M0 (M0 = 446 957 convient) tel que, pour toute suite bi-infinie (m_k), k ∈ Z, d'entiers impairs m_k ≥ M0, il existe une solution définie pour tout temps, sans collision, dont toutes les distances mutuelles restent supérieures à 0,17, et dont la suite des alignements est

    …  2 [3 1 3 1 … 3] 2  1 [3 2 3 2 … 3] 1  2 [3 1 3 1 … 3] 2  1 …

le k-ième crochet contenant exactement m_k lettres. Les corps 1 et 2 s'éloignent à tour de rôle, le corps 3 ne part jamais : pendant l'excursion de l'un, l'autre et le corps 3 tournent l'un autour de l'autre et passent au milieu à tour de rôle, m_k fois exactement.

Les m_k sont forcément impairs pour ce mécanisme (voir le point 7) : la binaire fait un nombre entier de tours complets entre deux passages.

Si la suite (m_k) est périodique, on peut choisir la solution périodique, à une rotation et une renumérotation près.

**Corollaire 1 (mouvements oscillatoires).** Si (m_k) n'est pas bornée quand k → +∞, la solution est oscillatoire : la plus grande distance n'est pas bornée, mais elle redescend une infinité de fois sous une valeur fixe.

**Corollaire 2 (les seize combinaisons de Chazy).** Dans le passé comme dans le futur, chacun des quatre comportements suivants est réalisé, et toutes les combinaisons passé/futur existent : borné, oscillatoire, parabolique (un corps s'en va avec une vitesse qui tend vers 0), hyperbolique (un corps s'en va avec une vitesse qui tend vers une limite non nulle).

**Corollaire 3.** Le système contient un sous-système semi-conjugué au décalage de Bernoulli sur une infinité de symboles ; son entropie topologique est strictement positive.

Toutes les inégalités vérifiées sont strictes. On peut donc s'attendre à ce que les mêmes énoncés restent vrais pour des masses proches de l'égalité et un moment cinétique petit. Ce n'est pas démontré ici : avec deux masses différentes, le renversement R n'est plus une symétrie, et il faudrait deux fenêtres au lieu d'une.

**Ce qui était connu.** Guardia, Martín, Paradela et Seara (arXiv 2207.14351) démontrent l'existence de mouvements oscillatoires et d'ensembles chaotiques pour toutes les masses, sauf trois masses égales, avec un corps très lointain (grand moment cinétique). Robinson (1984), après Easton et McGehee, a montré qu'il suffit de trouver une orbite homocline à l'infini vérifiant trois conditions ; Moeckel (« Symbolic dynamics in the planar three-body problem », 2007) note que la troisième, la dilatation des deux directions neutres, n'a jamais pu être vérifiée rigoureusement, et contourne la difficulté pour un moment cinétique petit mais non nul, pour presque toutes les masses, avec des passages tout près de la collision triple. Tanikawa et Umehara (Celest. Mech. Dyn. Astron. 70, 1998) ont annoncé, sur simulations, des orbites oscillantes pour trois masses égales sans rotation, et décrit un scénario de preuve. L'idée des fenêtres et du retour par l'infini vient de ces travaux ; ce qui est fait ici est la vérification complète dans le cas des masses égales et de L = 0.

## 2. Coordonnées et symétrie

Variables régularisées (a, b) ∈ R⁶ : la distance entre les corps i et j vaut a_i² + a_j², b_k est l'impulsion conjuguée de a_k (a_k = 0 si et seulement si le corps k est au milieu), le temps est changé par dt = r12 r13 r23 dτ. Avec r_k = a_i² + a_j², s = a_1² + a_2² + a_3², m_k = a_l b_i − a_i b_l (k, i, l en ordre cyclique), l'énergie −1 s'écrit

    K(a,b) = Σ r_k (m_k² + s b_k²)/8 − (r1r2 + r2r3 + r3r1) + r1r2r3 = 0

et le mouvement est celui du hamiltonien K sur le niveau K = 0, à rotation près (L = 0). Les équations sont polynomiales. Les permutations des indices, les changements de signe (a_k, b_k) → −(a_k, b_k), et (a, b, τ) → (a, −b, −τ) sont des symétries.

**Renversement R** : (a1, a2, a3, b1, b2, b3) → (a2, a1, a3, −b2, −b1, −b3), avec renversement du temps. Physiquement : renverser le temps, prendre l'image dans un miroir, échanger 1 et 2. Le passé de z est donc l'image par R du futur de Rz.

## 3. La fenêtre

La section est l'ensemble des triangles isocèles a1 = a2 : a = (α, α, γ), b = (β + σ, −β + σ, ζ), où β > 0 est fixé par K = 0. Pour y = (y1, y2, y3, y4) ∈ [−1, 1]⁴ on pose

    X1 = u y1,  X2 = u y2,  X3 = p y3 + Q(X1, X2),  X4 = p y4 + Q(X2, X1),   u = 0,02,  p = 0,002
    Q(s, t) = 3,172 s² + 1,0126 s t + 0,8441 t²
    α = 0,47243015141   − 0,302920 (X1 + X2) − 0,1265250 (X3 + X4)
    γ = 0,6483976737507 + 0,062263 (X1 + X2) − 0,0980250 (X3 + X4)
    σ =                   0,573529 (X1 − X2) − 0,0557000 (X3 − X4)
    ζ =                  −0,872853 (X1 − X2) − 1,4984500 (X3 − X4)

et N = { z(y) }. Le centre est, à 10⁻¹⁰ près, un point d'une orbite parabolique symétrique : le corps 2 part à l'infini avec une vitesse qui tend vers 0, et le corps 1 en vient de la même façon. On a exactement

    R z(y1, y2, y3, y4) = z(y2, y1, y4, y3).        (3.1)

## 4. Les quantités suivies

Quand le corps k est loin des deux autres, i et j : ξ = q_j − q_i, η = q_k − (q_i + q_j)/2, r = |ξ|, R = |η|. Alors

    ξ'' = −2ξ/r³ + P,   η'' = −3η/R³ + F,
    P = g(η − ξ/2) − g(η + ξ/2),   F = −(3/2)[g(η + ξ/2) + g(η − ξ/2) − 2g(η)],   g(x) = x/|x|³.

On note c = ξ × ξ', h = |η'|²/2 − 3/R, e = (ξ' × c)/2 − ξ/r (vecteur de Laplace de la binaire), f = (η' × c_o)/3 − η/R avec c_o = η × η' = −3c/4 (car L = 0), w = e × f, g = e · f. L'énergie s'écrit −1 = h_i/2 + 2h/3 + W, avec h_i = |ξ'|²/2 − 2/r et W = 2/R − 1/|η − ξ/2| − 1/|η + ξ/2|. Avec κ = 1,935251 et c* = 0,829176667 :

    U = (c − c*)/2 + w/(2κ),    S = (c − c*)/2 − w/(2κ).

Par R, c, h, g et R sont conservés, w et R' changent de signe : **U et S sont échangés**.   (4.1)

## 5. Ce que l'ordinateur certifie (fenalg.cpp)

Pour tout y ∈ [−1, 1]⁴, le mouvement issu de z(y) atteint, à un instant t0(y) qui dépend continûment de y, un état tel que :

    (5.1)  R ≥ 25,3515 et R' ≥ 0,481, le corps lointain étant le corps 2 ; de z(y) à cet instant, les distances mutuelles restent ≥ 0,1766 ; les 46 alignements traversés sont 2, puis 3, 1, 3, 1, …, 3, les mêmes pour tout y ;
    (5.2)  0,80300 ≤ c ≤ 0,85517 ;  |h| ≤ 0,00230 ;  g ≤ −0,5193 ;  −0,00532 ≤ S ≤ 0,005765 ;
    (5.3)  si y1 = 1, U ≥ 0,019074 ; si y1 = −1, U ≤ −0,020152 ;
    (5.4)  si y3 = 1, h ≥ 0,001741 ; si y3 = −1, h ≤ −0,001714.

**Méthode.** Toute la fenêtre est transportée en une seule fois. L'état est un sextuplet d'éléments de l'algèbre de Banach A des séries en (y1, …, y4) absolument convergentes sur |y_j| ≤ 1, normée par la somme des valeurs absolues des coefficients. Chaque élément est un polynôme (poids ≤ 9, 245 monômes) plus une erreur bornée en norme, qui contient les arrondis et les termes tronqués. Les équations étant polynomiales, elles ont un sens dans A, et l'évaluation en y est un morphisme : une borne en norme vaut pour tous les y à la fois.

- *Un pas.* Développement de Taylor en temps à l'ordre 18. Le reste est borné par une série majorante : si W vérifie 8h (|F(z)| + |DF(z)| W + M(|z| + W) − M(|z|) − DM(|z|) W) ≤ W, où M est le polynôme majorant du champ, alors Σ_{n≥1} |z_n| (8h)^n ≤ W, et le reste au pas h est au plus W 8^{−19}.
- *Pas dépendant de y.* La durée du pas est un polynôme en y, choisi pour que tous les mouvements restent en phase. Cela ne demande aucune justification : on suit la même orbite, à un autre instant.
- *Erreurs.* Si E_k est l'écart entre le vrai état et le polynôme calculé, E_{k+1} = V_k E_k + (défaut du pas) + (terme quadratique), où V_k ∈ A^{6×6} est la dérivée du pas, calculée elle aussi en série. On ne multiplie pas les normes : on calcule les produits V_m ⋯ V_l dans A, par blocs, et l'on borne E_m = Σ_l (V_{m−1} ⋯ V_{l+1}) (injection au pas l). Les erreurs commises sur ces produits sont elles-mêmes réinjectées. Le terme quadratique est borné par un lemme de Grönwall terme à terme.
- *Fin.* 2 368 pas, erreur finale 3,6·10⁻⁶ sur l'état, 4,3·10⁻⁵ sur U et S, 9,7·10⁻⁶ sur h.

## 6. Le lemme de la zone lointaine

On pose R1 = 25. Soit une solution qui, à un instant t0, vérifie R ≥ R1, R' > 0 et (5.2). Soit ]ta, tb[ le plus grand intervalle contenant t0 où R > R1.

**Lemme.** Sur cet intervalle : (a) c, e, f, h varient au total d'au plus ε_c = 0,00473, ε_e = 0,00547, ε_f = 0,000511, ε_h = 7,34·10⁻⁵, et U et S d'au plus ε_U = 0,003855 ; (b) R'' < 0 ; (c) l'angle χ de η vers ξ est strictement croissant ; (d) 0,198 ≤ r ≤ 0,803 ; (e) si h(t0) > ε_h, alors tb = +∞ et R → ∞ ; si h(t0) < −ε_h, alors tb < +∞ ; (f) si h ≤ −0,00153078 sur l'intervalle, sa durée est au plus 334 671 et la binaire y fait au plus 446 837 demi-tours.

*Preuve.* On suppose d'abord r ≤ X et |c| ≤ C sur un intervalle plus petit, avec des valeurs un peu larges ; les conclusions obtenues sont strictement meilleures, et l'argument de continuité habituel conclut. Soit ρ = R − r/2 ≥ R/k, k = R1/(R1 − X/2).

*Forces.* |Dg(x)| ≤ 2/|x|³ et |D²g(x)[u,u]| ≤ 6|u|²/|x|⁴ donnent |P| ≤ 2r/ρ³, |F| ≤ (9/4) r²/ρ⁴ ; de plus ξ × P = (ξ × η)(|η − ξ/2|⁻³ − |η + ξ/2|⁻³), d'où |ξ × P| ≤ (3/2) R² r²/ρ⁵.

*Dérivées.* c' = ξ × P ; |e'| ≤ (|P||c| + |ξ'||ξ × P|)/2 ≤ r|c|/ρ³ + (3/4)|ξ'| r² R²/ρ⁵ ; |h'| ≤ |η'||F| ; |f'| ≤ (|F||c_o| + |η'| (3/4)|c'|)/3. Sur une ellipse de demi-grand axe a = −1/h_i : r|c| ≤ (3√3/4) a√(2a) et |ξ'| r² ≤ √(27a³/8). L'énergie donne a (h_i = −2 − 4h/3 − 2W, |W| ≤ r²/(2ρ³)), puis |e|² = 1 − c²/(2a) et r ≤ a(1 + |e|).

*L'intégrale A = ∫ dt/R³.* On a R'' = −3/R² + c_o²/R³ + F·η/R et R'² = 2h + 6/R − c_o²/R². Si h ≥ −θ (θ ≥ 0) et λ = 2θ/3,

    d/dt (R'/R + λR') ≤ −9/R³ + (−3λ + 2θ)/R² + b/R³ = −(9 − b)/R³,   b = 2c_o²/R1 + λc_o² + K(1/R1² + λ/R1),  K = (9/4) r² k⁴.

Donc (9 − b) A ≤ (|R'(ta)| + |R'(tb)|)(1/R1 + λ), avec |R'|² ≤ 6/R1 + 2h aux bouts. Cela donne A ≤ 0,004504. De même ∫ dt/R² ≤ (|R'(ta)| + |R'(tb)|)/(3 − c_o²/R1 − K/R1²) = J.

*Variations.* ε_c, ε_e viennent de A ; ε_h et ε_f de ∫|R'|/R⁴ dt ≤ 2/(3R1³) et ∫|R'|/R³ dt ≤ 1/R1² (R monte puis descend une seule fois, par (b)). Enfin |Δw| ≤ ε_e|f| + |e|ε_f + ε_eε_f et ε_U = ε_c/2 + ε_w/(2κ).

*(c)* χ' = c/r² + 3c/(4R²) > 0. *(e)* Si h > 0 sur l'intervalle, R'² > 6/R − c_o²/R² > 0. Si h ≤ −δ < 0, R ≤ 3/δ est bornée, R'' ≤ −cste < 0, et R' s'annule puis R redescend. *(f)* d/dt(RR') = 2h + 3/R + F·η donne 2δT ≤ 3∫dt/R + K A + 2R1|R'| ≤ 3√(JT) + …, d'où T. Un tour complet dure ∫ r²/|c| dψ avec r = (c²/2)/(1 + e·ξ/r) : on compare à l'ellipse de départ, à la variation des éléments près. ∎

Les valeurs numériques sont calculées par `lointain.py` en arithmétique d'intervalles, à partir des polynômes certifiés du point 5.

**La condition décisive** est alors satisfaite :

    min |U| sur y1 = ±1  =  0,019074   >   max |S| + 2 ε_U  =  0,005765 + 0,007710  =  0,013475.        (6.1)

C'est la troisième condition de Robinson : pendant le passage près des trois corps, la direction U est dilatée (d'un facteur 4,3 environ) plus que la zone lointaine ne peut la brouiller.

## 7. Enchaîner les excursions

Pour z = z(y) ∈ N, soit t1(z) ≤ t0(z) le dernier instant avant t0 où R = R1 : R'' < 0 et R'(t0) > 0 donnent R'(t1) > 0, donc t1 est continue. Par (3.1), le passé de z croise R = R1 de la même façon, avec les éléments obtenus par (4.1) à partir de Rz.

On fixe un entier **pair** n assez grand et on veut relier z ∈ N à z' ∈ N : l'orbite de z, après son excursion, doit revenir sur l'état d'arrivée de z', la binaire ayant fait n/2 tours complets. Les corps s'identifient ainsi : le corps 2 de z, qui vient de partir, est le corps 1 de z', qui arrive ; le corps 3 reste le corps 3 ; le corps 1 de z est le corps 2 de z'. Le vecteur ξ = q_1 − q_3 de z correspond à q_2 − q_3 pour z'. Soit T(z) l'instant du retour en R = R1 (+∞ s'il n'a pas lieu), et t_s(z) = min(T(z), instant où χ a augmenté de πn + 100 depuis t1). C'est une fonction continue, car les deux croisements sont transverses. (La constante 100 suffit : le mot (5.1) est le même pour tout y, donc χ(t0) reste dans un intervalle fixe de longueur π ; entre t1 et t0, la durée est au plus 0,493/0,481 et χ' ≤ 22, donc χ varie d'au plus 22,6. Il en va de même à l'arrivée, et |χ(t1) − χ'| ≤ 2π + 45,2 < 100.) On écrit quatre équations entre l'état de z à l'instant t_s et l'état d'arrivée de z' (indice ') :

    (E1)  τ(h) − h' = 0     où τ tronque à l'intervalle [−0,0016041 ; 0,00011]
    (E2)  χ − χ' − πn = 0   (angles relevés continûment)
    (E3)  U − U' = 0
    (E4)  S − S' = 0

**Signes sur les faces.** D'après le lemme, (4.1) et le point 5 :

- si y1(z) = ±1, |U(z)| ≥ 0,019074 − ε_U et |U'| = |S(Rz')| ≤ 0,005765 + ε_U : (E3) a le signe de y1(z), par (6.1) ;
- si y2(z') = ±1, S' = U(Rz') et Rz' a pour première coordonnée y2(z') : (E4) a le signe opposé à y2(z') ;
- si y3(z) = 1, h > 0 pour toujours, il n'y a pas de retour, χ a augmenté de πn + 100 : (E2) > 0. Si y3(z) = −1, l'excursion fait au plus 446 837 demi-tours : (E2) < 0 dès que n dépasse ce nombre, à une constante près ;
- si y4(z') = 1, h' ≥ 0,001741 − ε_h > 0,00011 : (E1) < 0. Si y4(z') = −1, h' ≤ −0,001714 + ε_h < −0,0016041 : (E1) > 0.

Pour une suite finie de fenêtres z^1, …, z^K, chaque couple de fenêtres voisines donne quatre équations, commandées par y1 et y3 de la première, y2 et y4 de la seconde. Chaque inconnue commande au plus une équation ; on complète aux deux bouts par des valeurs fixées à volonté, ou l'on referme la chaîne. Toutes ces fonctions sont continues sur [−1, 1]^{4K}, et chacune change de signe entre les deux faces de l'inconnue qui la commande, quelles que soient les autres. Le **théorème de Poincaré et Miranda** donne un zéro commun.

**Au zéro, l'orbite est bien recollée.** Par (E2), χ a augmenté d'une quantité finie inférieure à πn + 100, donc t_s = T : le retour a eu lieu. Au sommet de l'excursion R' = 0, donc h = c_o²/(2R²) − 3/R < 0, et h ≤ ε_h < 0,00011 au retour ; si h était ≤ −0,0016041, elle resterait ≤ −0,00153078 pendant l'excursion, qui ferait trop peu de demi-tours (lemme, (f)), ce que (E2) interdit. La troncature n'agit donc pas, et h = h'. Les deux états ont mêmes R = R1, h, c, w et même direction de la binaire modulo 2π (n est pair), avec R' < 0. Ils coïncident, à une rotation près : R, R', c_o donnent η, η' et f ; si e et e' sont les deux vecteurs de Laplace, w = w' impose e' = e + μf ; l'égalité des énergies donne μ(g + g') = −c²(W' − W), dont le membre de droite est au plus 10⁻⁴|μ| alors que |g + g'| ≥ 1 ; donc μ = 0, et (c, e) avec la direction de ξ déterminent ξ et ξ'. (Avec n impair, on ne pourrait pas conclure en échangeant les deux corps de la binaire : cet échange change e en −e, donc g en −g, alors que g ≤ −0,51 au départ comme à l'arrivée. Un essai numérique le confirme : avec n impair, les quatre équations ont encore un zéro commun, mais la distance r de la binaire y vaut 0,247 d'un côté et 0,565 de l'autre.)

**Compte des alignements.** Loin, un alignement a lieu à chaque fois que χ ∈ πZ, et le corps du milieu est alors, à tour de rôle, l'un et l'autre corps de la binaire. Près, la suite est donnée par (5.1) et son image par R : autour de chaque fenêtre on lit … 3, 2, 3, 1 | 2, 3, 1, 3 …. La première lettre après le passage de 2 au milieu est 3, et la dernière avant son retour aussi : le nombre m d'alignements de la binaire pendant l'excursion est impair, égal à n plus une constante ; tout entier impair m ≥ M0 = 446 957 est atteint. Le corps qui part ensuite est le « 2 » de la nouvelle fenêtre, c'est-à-dire l'ancien 1.

**Suites infinies.** Pour une suite bi-infinie, on résout le problème pour les indices |k| ≤ J, puis on fait tendre J vers l'infini en extrayant une sous-suite (N est compacte). Pour m_k fixé, la durée de l'excursion k est bornée indépendamment de J, et les distances restent supérieures à 0,17 : la limite suit la suite entière.

## 8. Les mouvements finaux et l'entropie

*Oscillatoire.* Si m_k → ∞ le long d'une sous-suite, le sommet de l'excursion s'éloigne à l'infini : si R restait ≤ M, on aurait R'' ≤ −2,9/M² et l'excursion durerait au plus R'(t1) M², donc compterait un nombre borné d'alignements. Entre deux excursions, l'orbite repasse dans N, qui est compacte.

*Hyperbolique.* À la dernière fenêtre, y1 et y3 sont libres. Avec y3 = 1, h reste supérieure à 0,0016 : R' tend vers une limite non nulle.

*Parabolique.* On fait tendre m_K vers l'infini, toutes les autres données étant fixées, et on extrait une limite z. Son orbite ne revient pas : sinon, par transversalité, les orbites voisines reviendraient au bout d'un temps borné. Donc R → ∞ et h tend vers une limite h∞ ≥ 0. Si h∞ > 0, h serait supérieure à h∞/2 à partir d'un certain moment, et le resterait pour les orbites voisines, d'après le lemme appliqué à partir d'un R plus grand : elles ne reviendraient pas non plus. Donc h∞ = 0.

*Borné.* Suite bornée. Le passé se traite par R. Les deux bouts d'une chaîne se choisissent indépendamment, d'où les seize combinaisons.

*Décalage de Bernoulli.* On se restreint aux suites (m_k) qui ne prennent que deux valeurs impaires fixées, assez grandes. L'ensemble des solutions obtenues est compact, et le temps entre deux passages dans N est borné. On prend pour section l'alignement où le corps qui part passe au milieu, juste après chaque fenêtre : le croisement y est transverse. L'application de premier retour envoie continûment l'ensemble sur toutes les suites de deux symboles, avec le décalage. L'entropie est donc strictement positive.

## 9. Contrôles

- `verif.cpp`, écrit séparément : équations de Newton en coordonnées cartésiennes, précision étendue, éléments calculés par leurs définitions. Sur 60 points de N, dont les 16 coins, les valeurs de h, U, S, c, w s'écartent des polynômes certifiés d'au plus 1,4·10⁻¹², pour des erreurs annoncées de 10⁻⁵ à 7·10⁻⁵.
- `test_pentes.cpp` : les dérivées qui propagent les erreurs coïncident avec des différences finies de l'intégrateur.
- `test_lemme.cpp` : des excursions entières simulées (jusqu'à R = 1 499 et 94 540 alignements) donnent des variations de c, e, f, h de 1,6 à 50 fois plus petites que les bornes du lemme, et A = 0,00447 pour une borne de 0,00450.
- Une relecture indépendante (une autre instance de Claude, avec ses propres programmes) a trouvé une erreur dans la première rédaction : les m_k doivent être impairs. L'énoncé et la preuve ont été corrigés. Elle a refait les inégalités du lemme, lancé 9 000 mouvements depuis N et 34 excursions entières, et relu le programme. Trois tests manquaient dans `fenalg.cpp` (tube d'un pas calculé avec l'erreur du début du pas, double passage par un alignement, taille de l'erreur pendant le pas) : ils ont été ajoutés, et le calcul refait donne les mêmes polynômes.
- `chiffres.cpp` calcule par la méthode de Newton des orbites périodiques à excursions prescrites, par exemple 16 excursions qui codent les 16 premiers chiffres de π. Ce mouvement-là est démontré à part, par un calcul certifié (`certpi.cpp`, `pi16_cert.txt`) : il se referme après 1 328 alignements, à une rotation et une renumérotation près.

## 10. Ce qui n'est pas fait

Le calcul du point 5 est en virgule flottante avec arrondis bornés ; il n'a pas été contrôlé par Coq. L'hyperbolicité au sens des dérivées n'est pas démontrée (l'argument est topologique). M0 n'est pas optimal : la méthode de Newton trouve des orbites avec quelques dizaines d'alignements par excursion. Aucun spécialiste n'a relu ce texte.
