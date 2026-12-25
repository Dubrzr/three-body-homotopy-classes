# Trois masses égales, rotation nulle : dicter la durée de chaque excursion, et qui part ensuite

Ce texte prolonge `preuve.md` du dossier « oscillations » (résultat VII), noté [O]. On garde ses notations, son lemme de la zone lointaine et sa méthode de calcul. Seuls changent le nombre de fenêtres et l'enchaînement.

## 1. L'énoncé

Problème plan des trois corps, loi de Newton, G = 1, masses 1, 1, 1, centre de masse fixe, moment cinétique nul, énergie −1.

**Théorème.** Il existe un entier M1 (362 985 convient) tel que, pour toute suite bi-infinie (m_j) d'entiers m_j ≥ M1 **sans deux termes pairs consécutifs**, il existe une solution sans collision, définie pour tout temps, faite d'excursions successives : pendant la j-ième, un corps t_j s'éloigne et revient, et les deux autres passent au milieu à tour de rôle, exactement m_j fois. De plus :

- si m_j est impair, t_{j+1} = t_{j−1} : c'est le voyageur précédent qui repart ;
- si m_j est pair, t_{j+1} est le troisième corps, différent de t_{j−1} et de t_j.

La suite complète des alignements est … t_{j−1} t_j [m_j lettres] t_j t_{j+1} [m_{j+1} lettres] t_{j+1} t_{j+2} …, sans aucun autre.

Si la suite (m_j) est périodique, on peut choisir une solution périodique, à une rotation et une renumérotation près.

**Conséquences.**

1. Les trois corps peuvent s'éloigner chacun une infinité de fois, chacun aussi loin qu'on veut (prendre (m_j) non bornée). Le résultat VII ne donnait que deux voyageurs.
2. *Un message libre.* Pour toute suite (x_i) à valeurs dans {2, 3}, il existe une solution dont les voyageurs sont, dans l'ordre, … 1, x_0, 1, x_1, 1, x_2, … : on prend impairs les nombres des excursions de x_i, et celui de l'excursion de 1 qui sépare x_i de x_{i+1} impair si x_i = x_{i+1}, pair sinon.
3. Comme dans [O], une suite finie peut se prolonger, dans le futur comme dans le passé, par un départ sans retour, lent ou rapide. Le corps venu de l'infini et celui qui y part peuvent être les mêmes ou non, au choix.

Les suites avec deux nombres pairs de suite ne sont pas exclues : la méthode ne dit rien d'elles. (Il existe numériquement une solution symétrique où les trois corps partent dans l'ordre circulaire 1, 2, 3, 1, 2, 3, tous les nombres étant pairs. On n'a pas trouvé de passage entre elle et les autres.)

## 2. Deux sortes de recollements

Le passage près des trois corps utilisé dans [O] fait partie d'une famille à deux paramètres de passages paraboliques, sans collision, tous de même mot. On la repère par deux angles : celui de (g, w) à la sortie, (g, w) = (e·f, e×f), et le même à l'entrée, lu sur l'image par la symétrie R (renversement du temps, miroir, échange 1 ↔ 2).

Soit z l'état au passage j, et z' au passage j + 1. Les corps s'identifient de deux façons.

- **Recollement impair (s).** Le corps 3 de z est le corps 3 de z', le corps 1 de z est le corps 2 de z', le corps 2 de z (le voyageur) est le corps 1 de z'. Alors ξ = q_1 − q_3 pour z est q_2 − q_3 pour z'. C'est le cas de [O]. La binaire fait un nombre pair n de demi-tours.
- **Recollement pair (d).** Le corps 1 de z est le corps 3 de z', le corps 3 de z est le corps 2 de z', le voyageur est le corps 1 de z'. Alors q_2 − q_3 pour z' est −ξ. La binaire fait un nombre impair n de demi-tours, et son vecteur de Laplace, lu dans les étiquettes de z', change de signe.

Notons (c, g, w)(z) les éléments à la sortie de z, et (c°, g°, w°) ceux à la sortie de Rz'. D'après les formules de [O], point 4, se recoller demande, avec h = h' et l'égalité des angles,

    (s)   c = c°,  g = g°,  w = −w° ;        (d)   c = c°,  g = −g°,  w = w°.

Numériquement, un recollement impair se fait près de l'angle π, et un recollement pair près de l'angle π/2 (g ≈ 0).

**La parité.** La première lettre après le passage du voyageur 2 est 3, et la dernière avant son retour est le corps 3 de z' ([O], compte des alignements). Dans le cas (s), c'est encore le corps 3 de z, et le nombre m de lettres, qui alternent, est impair. Dans le cas (d), c'est le corps 1 de z : m est pair. Le voyageur suivant est le corps 2 de z' : c'est le corps 1 de z dans le cas (s), c'est-à-dire le voyageur précédent, et le corps 3 de z dans le cas (d).

## 3. Les huit fenêtres

Une fenêtre porte une étiquette p(a|b)q : a et b sont les sortes des recollements juste avant et juste après le passage, p et q ceux d'encore avant et d'encore après. Sans deux d consécutifs, il y en a huit :

    1 : s(s|s)s    2 : s(s|s)d    3 : d(s|s)s    4 : d(s|s)d    5 : s(s|d)s    6 : s(d|s)s    7 : d(s|d)s    8 : s(d|s)d

La symétrie R renverse les étiquettes : elle échange 2 et 3, 5 et 6, 7 et 8, et conserve 1 et 4.

Chaque fenêtre est l'image de [−1, 1]⁴ par quatre polynômes de degré 3 (`carte1.txt`, `carte2.txt`, `carte4.txt`, `carte5.txt`, `carte7.txt` ; les autres sont les images par R). À peu près, y1 règle l'angle de sortie, y2 l'angle d'entrée, y3 et y4 les énergies extérieures h de sortie et d'entrée (±0,0019 autour de −0,0001). Rien n'est supposé sur ces cartes, sauf qu'elles sont ces polynômes : les fenêtres 1 et 4 sont exactement symétriques par R.

## 4. Ce que l'ordinateur certifie

`fenalgG.cpp` transporte chaque fenêtre d'un seul coup, comme dans [O], point 5, avec les corrections de la relecture. Degré 9 ou 10. Résultats (`fenetre1.log` à `fenetre8.log`) : partout sur chaque fenêtre, le mouvement atteint R ≥ R1 avec R' > 0, sans collision, après la même suite d'alignements 2, 3, 1, 3, 1, …

| fenêtre | lettres | c | g | w | R1 | c varie d'au plus |
|---|---|---|---|---|---|---|
| 1 : s(s|s)s | 60 | [0,7897 ; 0,8719] | [−0,6115 ; −0,4880] | [−0,0456 ; 0,0565] | 30 | 0,000566 |
| 2 : s(s|s)d | 60 | [0,8435 ; 0,8973] | [−0,5337 ; −0,4279] | [0,0499 ; 0,1235] | 30 | 0,000711 |
| 3 : d(s|s)s | 60 | [0,8061 ; 0,8756] | [−0,5880 ; −0,4831] | [−0,0620 ; 0,0335] | 30 | 0,000559 |
| 4 : d(s|s)d | 60 | [0,8584 ; 0,9002] | [−0,5109 ; −0,4266] | [0,0350 ; 0,0986] | 30 | 0,000589 |
| 5 : s(s|d)s | 46 | [0,9517 ; 0,9630] | [−0,0431 ; 0,0442] | [0,2669 ; 0,3038] | 25 | 0,000318 |
| 6 : s(d|s)s | 46 | [0,8531 ; 0,8954] | [−0,5051 ; −0,4450] | [−0,1284 ; −0,0342] | 25 | 0,000984 |
| 7 : d(s|d)s | 46 | [0,9547 ; 0,9623] | [−0,0487 ; 0,0375] | [0,2702 ; 0,2933] | 25 | 0,000318 |
| 8 : s(d|s)d | 60 | [0,8925 ; 0,9163] | [−0,4488 ; −0,4007] | [−0,0311 ; 0,0293] | 30 | 0,000305 |

## 5. Un lemme plus fin pour c

Le lemme de la zone lointaine de [O] (point 6) borne la variation de c par ε_c = (3/2) sup(r²) k⁵ A, avec A = ∫ dt/R³ : il ne tient pas compte des compensations pendant un tour de la binaire. Les recollements pairs demandent mieux.

**Lemme de moyenne.** Sous les mêmes hypothèses, sur toute l'excursion (R > R1), c varie d'au plus

    ε_c* = (3/2) [ (5/2) S A + 4 U/R1³ + (C_P/R1³ + 2U (C_o/R1² + K_e/(e_min R1³))) A ] + 6,3 sup(r)⁴ A/R1²,

où S = 2 a² |e| [ min(sup|e · f|, sup|e × f|) + |e| sup|η'| c_o/3 ], les deux sup étant ceux de la fenêtre augmentés de ce que le lemme de [O] permet à e · f et e × f de varier ; il faut e_min > 0 (ici e_min ≥ 0,256). U, C_P, K_e, C_o, e_min sont des constantes explicites (fonction `moyenne` de `lointain.py`).

*Preuve.* On a c' = (ξ × η) R⁻³ [(1 − x + y)^(−3/2) − (1 + x + y)^(−3/2)], x = ξ·η/R², y = r²/(4R²). Le crochet vaut 3x, à 7,5|x|y + 4,4|x|³ près (série à coefficients positifs, |x| ≤ 0,04). Donc c' = (3/2) r² sin 2φ/R³, à 6,3 r⁴/R⁵ près, φ étant l'angle de ξ vers η.

Soit E l'anomalie excentrique de l'ellipse osculatrice, ν l'angle de e vers η, s = √(1 − e²), N = a^(7/2)/√2, et

    U1 = N [ (1 + e²/2) sin 2E/2 − (e/6)(1 − e²/2) sin 3E − (5e/2)(1 − e²/2) sin E ],
    U2 = 2sN [ −(1 + e²) cos 2E/4 + e cos E + (e/3) cos³E ],     Φ = U1 sin 2ν − U2 cos 2ν.

Le long d'un mouvement de Kepler, U1' = X² − Y² − (5/2) a²e² et U2' = 2XY, (X, Y) étant les coordonnées de ξ dans le repère de e : on le vérifie avec X = a(cos E − e), Y = as sin E, dt = (a^(3/2)/√2)(1 − e cos E) dE. Pour le vrai mouvement s'ajoutent les termes dus à la variation de a, e et E sous l'effet de P, et à celle de ν :

    r² sin 2φ = (5/2) a²e² sin 2ν + Φ' − (termes en P) − 2ν' (U1 cos 2ν + U2 sin 2ν).

On divise par R³, on intègre, et on intègre Φ'/R³ par parties : |Φ| ≤ U = sup|U1| + sup|U2|, et ∫ 3|R'|/R⁴ dt ≤ 2/R1³ car R monte puis descend une seule fois. Avec |a'| ≤ 2a²√(2a) k³/R³, |e'| ≤ K_e/R³ (lemme de [O]), et, ξ étant inchangé à l'instant où P agit,

    aE'_P = −[ ω' a (s sin²E + (cos E − e) cos E/s) + a' e sin E + a|e|' sin E + a (s'/s) sin E cos E ],   |ω'| ≤ |e'|/|e|,

les termes en P sont au plus C_P/R⁶, et |ν'| ≤ C_o/R² + K_e/(e_min R³). Enfin a²e² sin 2ν = 2a² (e · η̂)(e × η̂) avec η̂ = η/R = (η' × c_o)/3 − f : chacun des deux facteurs est au plus |e|, |e · η̂| ≤ |g| + |e||η'|c_o/3 et |e × η̂| ≤ |w| + |e||η'|c_o/3. ∎

`essai_moyenne.py` compare cette identité à quatre mouvements intégrés directement : l'écart est celui qu'annoncent les termes négligés. Dans ces quatre essais, c ne varie que de 0,00003 à 0,0004 ; sur des excursions entières parties de la fenêtre 6, la relecture a trouvé jusqu'à 0,0006, pour une borne de 0,00099.

## 6. Les conditions

`lointain.py` calcule, pour chaque fenêtre, les constantes de ces deux lemmes pour son rayon R1, puis contrôle les conditions de recollement.

Deux fenêtres consécutives, d'étiquettes ?(a|b)q et a(b|q)?, sont compatibles. Notons A la première, et B l'image par R de la seconde, d'étiquette ?(q|b)a. Il y a treize couples (A ; B). Pour chacun, on choisit deux formes linéaires L1 et L2 en (c, w) pour un recollement impair, en (c, g) pour un recollement pair. On note L* la même forme lue à l'arrivée : c → c°, w → −w° ou g → −g°. On vérifie :

    L1(A) sur y1 = 1   >  max L1*(B) + erreurs,      L1(A) sur y1 = −1  <  min L1*(B) − erreurs,
    L2*(B) sur y1 = 1  >  max L2(A) + erreurs,       L2*(B) sur y1 = −1 <  min L2(A) − erreurs,

où « erreurs » majore la variation des éléments entre l'endroit où chaque fenêtre est lue et l'endroit où l'on compare les deux états. On les compare au même rayon, R* = max(R1(A), R1(B)). Pour A, on compte toute l'excursion au-delà de R1(A). Pour B, si R1(B) = R*, on ne compte que l'instant qui sépare le passage en R = R* de sa lecture. Si R1(B) < R*, ce qui arrive pour les couples (2 ; 6) et (4 ; 6), on compte pour B aussi toute la variation que le lemme permet au-delà de R1(B). (Une première version comptait là un court instant seulement : c'était un trou, trouvé à la relecture.) Les treize couples satisfont les quatre inégalités :

| couple, sorte | marge E3 (y1 = 1) | marge E3 (y1 = −1) | marge E4 (y1 = 1) | marge E4 (y1 = −1) |
|---|---|---|---|---|
| (1 ; 1), s | 0,01475 | 0,03240 | 0,01475 | 0,03240 |
| (1 ; 3), s | 0,03850 | 0,01582 | 0,01651 | 0,03030 |
| (3 ; 1), s | 0,01652 | 0,03031 | 0,03851 | 0,01583 |
| (3 ; 3), s | 0,03988 | 0,01424 | 0,03988 | 0,01424 |
| (6 ; 2), s | 0,01444 | 0,02724 | 0,01313 | 0,01354 |
| (6 ; 4), s | 0,03589 | 0,01323 | 0,01262 | 0,01327 |
| (2 ; 6), s | 0,01077 | 0,01119 | 0,01167 | 0,02448 |
| (4 ; 6), s | 0,01039 | 0,01104 | 0,03336 | 0,01070 |
| (8 ; 8), s | 0,01439 | 0,01381 | 0,01439 | 0,01381 |
| (5 ; 5), d | 0,00131 | 0,00329 | 0,00131 | 0,00329 |
| (5 ; 7), d | 0,00250 | 0,00202 | 0,00087 | 0,00259 |
| (7 ; 5), d | 0,00087 | 0,00259 | 0,00250 | 0,00202 |
| (7 ; 7), d | 0,00188 | 0,00150 | 0,00188 | 0,00150 |

(Marges restantes, toutes erreurs retirées. La plus petite vaut 0,00087.)

Pour l'énergie : h sur y3 = 1 dépasse 3ε_h, et les excursions qui partent de y3 = −1 font au plus 362 825 demi-tours.

## 7. L'enchaînement

Soit une suite (m_j) comme dans l'énoncé. La parité de m_j donne la sorte a_j du recollement j, et le passage j reçoit la fenêtre d'étiquette a_{j−2}(a_{j−1}|a_j)a_{j+1}. Entre les passages j et j + 1, on écrit les quatre équations de [O], point 7 :

    (E1)  τ(h) − h' = 0,    (E2)  χ − χ' − πn = 0,    (E3)  L1 − L1* = 0,    (E4)  L2 − L2* = 0,

avec n pair ou impair selon la sorte, et τ la troncature à [−0,00183036 ; 0,00010080]. Elles changent de signe entre deux faces opposées de y4(z'), y3(z), y1(z) et y2(z') respectivement, quelles que soient les autres variables : c'est le contenu du point 6. L'état d'arrivée de z' est lu en R = R*. Pour les couples (2 ; 6) et (4 ; 6), c'est plus loin que R1(B), donc plus tôt : l'angle relevé χ' est plus petit, ce qui renforce le signe de (E2) sur y3(z) = 1 ; sur y3(z) = −1, l'excursion fait au plus 311 376 demi-tours, très en dessous du seuil. Le théorème de Poincaré et Miranda s'applique à toute chaîne finie, ouverte ou fermée. Le passage à la limite pour les chaînes infinies est celui de [O].

**Au zéro, l'orbite est bien recollée.** Comme dans [O], le retour a lieu, h = h', et les deux formes L1, L2, indépendantes, donnent c = c' et w = w' (impair) ou g = g' (pair), les quantités à l'arrivée étant ramenées aux étiquettes de z. Donc η, η' et f coïncident, à une rotation près. Soit ē le vecteur de Laplace de la binaire à l'arrivée de z', ramené aux étiquettes de z (il change de signe dans le cas pair).

- Cas impair : ē = e + μf, et l'égalité des énergies donne μ(g + ḡ) = −c²(W' − W). Le membre de droite est au plus 10⁻³|μ|, et |g + ḡ| ≥ 0,7 : g et ḡ sont tous les deux négatifs. Donc μ = 0.
- Cas pair : ē = e + μf⊥, où f⊥ est f tourné d'un quart de tour, et μ(w + w̄) = ± c²(W' − W) avec |w + w̄| ≥ 0,5 : w et w̄ sont tous les deux positifs. Donc μ = 0.

Avec la même direction de binaire (n a la bonne parité), les états coïncident.

**Compte.** Le nombre m d'alignements pendant l'excursion vaut n + l + l' − 5, où l et l' sont les longueurs des mots des deux fenêtres (60 ou 46) : la constante vaut 115, 101 ou 87. Tout entier m ≥ 362 985 de la bonne parité est donc atteint.

## 8. Partir de l'arrêt, puis suivre l'itinéraire dicté

**Théorème 2.** Soit (m_1, m_2, m_3, …) une suite d'entiers m_j ≥ 449 717, avec m_1 pair, m_2 et m_3 impairs, et sans deux termes pairs consécutifs. Il existe une solution sans collision, définie pour tout temps, où les trois corps sont à l'arrêt à l'instant 0, et dont les excursions suivantes comptent, dans l'ordre, m_1, m_2, m_3, … alignements de la paire. À partir de la deuxième, le voyageur suivant est donné par la règle du théorème. Pour une liste finie (m_1, …, m_K), K ≥ 4, qui vérifie les mêmes conditions lue dans les deux sens, il existe une telle solution périodique, à l'arrêt aussi après la K-ième excursion.

À partir de la quatrième excursion, tout est donc libre, avec la seule règle « pas deux nombres pairs de suite » : on lâche trois corps sans élan, et chacun des trois part ensuite aussi souvent et aussi loin qu'on veut.

*Preuve.* La courbe des triangles à l'arrêt d'où le corps 3 part à l'infini avec une vitesse qui tend vers 0 (mot 2, 1, 3, 2, 1, 2, 1, …, celle de la preuve sur les chutes libres) porte, à la sortie, des éléments (c, g, w) qui varient avec le point. Elle croise la courbe des éléments d'entrée des passages du point 3 en c ≈ 0,8700 (à R = 25), l'angle de (g, w) étant 3,2814.

On ajoute deux fenêtres. La **tranche D** est formée de triangles à l'arrêt : une famille polynomiale (Y1, Y3) ∈ [−1, 1]² (`carteD.txt`), où Y1 règle l'angle de sortie (3,2814 ± 0,045) et Y3 l'énergie h (−0,0001 ± 0,0019). La **fenêtre 9**, d'étiquette D(s|s)s, est de la même sorte que celles du point 3, avec l'angle d'entrée centré sur 3,002 (`carte9.txt`). `fen2.cpp` et `fenalgG.cpp` les transportent jusqu'à R = 25, et `lointainD.py` vérifie les conditions du point 6 pour les trois nouveaux couples :

| couple | marge E3 (y1 = 1) | marge E3 (y1 = −1) | marge E4 (y1 = 1) | marge E4 (y1 = −1) |
|---|---|---|---|---|
| (D ; R9) | 0,01125 | 0,01556 | 0,02810 | 0,02278 |
| (9 ; 1) | 0,01470 | 0,03114 | 0,02777 | 0,01358 |
| (9 ; 3) | 0,03824 | 0,01502 | 0,02922 | 0,01191 |

(D ; R9) relie l'arrêt au premier passage ; (9 ; 1) et (9 ; 3) relient la fenêtre 9 à la fenêtre 1 ou à la fenêtre 2, qui a pour image 3. Les couples suivants sont ceux du point 6. Dans la première fenêtre on n'a que deux inconnues, Y1 et Y3 : elles commandent (E3) et (E2). Les deux autres équations du premier recollement sont commandées par y2 et y4 de la fenêtre suivante. Le nombre d'équations est égal au nombre d'inconnues commandées, et le théorème de Poincaré et Miranda s'applique comme au point 7. La troncature est ici [−0,00167399 ; 0,00011116], commune aux huit fenêtres, à D, à 9 et à R9 ; les excursions qui partent de y3 = −1 font au plus 449 557 demi-tours. On fixe y1 et y3 de la dernière fenêtre, ou on la remplace par D, parcourue à l'envers : renverser le temps ne change pas un état à l'arrêt.

*Liste finie, arrêt aux deux bouts.* Numérotons les passages de 0 à K : la k-ième excursion va du passage k − 1 au passage k. Le passage 0 est D, le passage 1 la fenêtre 9, le passage 2 la fenêtre 1 ou 2. La liste vérifie les mêmes conditions lue à l'envers, donc le passage K − 2 est la fenêtre 1 ou 3, le passage K − 1 est R9, et le passage K est D à l'envers. Pour K = 4, les deux règles donnent la fenêtre 1 au passage 2. Pour K = 3 il faudrait un recollement de 9 à R9, qui n'a pas été vérifié. Les derniers recollements sont les images dans le temps des premiers ; ils ne demandent pas de calcul de plus, parce que `lointainD.py` retire chaque fois la plus grande des deux erreurs, celle du départ et celle de l'arrivée. La solution est à l'arrêt deux fois, donc périodique.
 Le passage à la limite pour une suite infinie est celui de [O], la première fenêtre restant une tranche à l'arrêt.

**La parité de m_1.** Près de D, la première lettre après celle du voyageur est celle du corps qui sera le voyageur suivant, et non l'autre comme près des fenêtres 1 à 8. Un recollement de sorte s donne donc un nombre pair de lettres pour la première excursion. Trois alignements, 2, 1, 3, précèdent cette excursion : ils font partie du départ, et ne sont pas comptés dans m_1.

**Contrôles.** Mêmes recoupements que pour les autres fenêtres : `verifG.cpp` et `verifF.cpp` s'accordent avec les polynômes certifiés à 7·10⁻¹⁰ près. Une simulation directe de départs pris dans D donne bien, au premier retour, un nombre pair de lettres (734, 732, …), l'entrée prévue …1, 2, 1, 3 | 2, 1, 3, 1, 3… et le voyageur prévu. L'instance de Claude citée au point 10 a relu ce point 8 et le tient pour juste. Elle a énuméré les 214 listes de sortes de recollements possibles pour K = 4 à 12, et n'y a trouvé que des couples vérifiés. Avec son propre intégrateur, elle a obtenu une solution à l'arrêt aux deux bouts, avec quatre excursions de 796, 791, 765 et 744 alignements. L'explication de la liste finie a été ajoutée à sa demande.

## 9. Contrôles

- `itineraire.cpp` cherche par la méthode de Newton des solutions périodiques à itinéraire donné, sans fenêtre ni borne. Il trouve celle des nombres 301, 301, 301, 301, 301, 302, 301, 302, et celle de 45, 57, 70, 81, 93, 106, 117, 129, 142 : la parité y décide bien du voyageur suivant.
- Cette seconde solution est démontrée à part (`certpi.cpp`, `trois9_cert.txt`) : durée 791,700804180952 ± 10⁻¹⁰, distances ≥ 0,0646, 858 alignements. Les voyageurs sont 2, 1, 2, 3, 2, 3, 1, 3, 1, et les distances atteintes vont de 10,96 à 21,42. La page la recalcule avec un troisième programme et compte les mêmes nombres.
- `verifG.cpp` compare les polynômes certifiés à des trajectoires calculées directement, en coordonnées cartésiennes et en précision étendue : sur 20 points de chacune des huit fenêtres, coins compris, les écarts sont au plus 3·10⁻¹⁰, pour des erreurs annoncées de 10⁻⁵ à 10⁻³, et les mots sont identiques.

## 10. Ce qui n'est pas fait

Le calcul est en virgule flottante avec erreurs bornées, sans contrôle par Coq. Une autre instance de Claude, restée à l'écart du travail, a relu ce texte et une partie des programmes, sans relancer les calculs certifiés : elle a refait les calculs du point 5, résolu numériquement les treize recollements avec son propre intégrateur, et trouvé le trou signalé au point 6, comblé depuis. Aucun spécialiste ne l'a lu.
